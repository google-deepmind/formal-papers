/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Analysis.PDE.BersVekuaSimilarity
import PaperLib.Analysis.PDE.PlanarWirtinger
import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-!
# A Priori Gradient Bounds for Planar Drift-Diffusion Equations with Oblique Boundary Conditions

This module constructs an explicit `C¹` radial polynomial averaging kernel on `ℂ`, establishes
its regularity, bounds, normalization, and holomorphic mean-value property, and combines it with
the Bers--Vekua similarity principle from `PaperLib.Analysis.PDE.BersVekuaSimilarity` and a
weighted maximum absorption argument to derive quantitative local gradient bounds in terms of
interior and boundary `L¹` norms for `C²` solutions of the planar constant-drift elliptic equation
`(1 / 2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0`, on arbitrary disks in the interior and up to a flat
boundary segment carrying a homogeneous oblique derivative condition `∂_y^+ v - r₀ ∂_x v = 0`, for
arbitrary radius `R > 0`, center, and drift bound `M : ℝ`.

## Main definitions

* `PaperLib.Analysis.PDE.polyRadialKernel`: explicit `C¹` radial polynomial kernel
  `φ₁(z) = (3 / π) * max(0, 1 - ‖z‖²)²` supported in the closed unit disk.

## Main results

* `PaperLib.Analysis.PDE.contDiff_polyRadialKernel`,
  `PaperLib.Analysis.PDE.polyRadialKernel_nonneg`,
  `PaperLib.Analysis.PDE.polyRadialKernel_eq_zero_of_one_le`,
  `PaperLib.Analysis.PDE.polyRadialKernel_le_one`,
  `PaperLib.Analysis.PDE.polyRadialKernel_fderiv_bounds`,
  `PaperLib.Analysis.PDE.integral_polyRadialKernel`, and
  `PaperLib.Analysis.PDE.holomorphic_polyRadialKernel_average`: `C¹` regularity, support, sup and
  gradient bounds, unit integral, and the holomorphic mean-value identity for `polyRadialKernel`.
* `PaperLib.Analysis.PDE.disk_interior_gradient_bound`: interior gradient bound on an arbitrary
  disk `D(p₀, R)` under arbitrary drift bound `M`.
* `PaperLib.Analysis.PDE.unitDisk_interior_gradient_bound`: unit-disk small-drift corollary.
* `PaperLib.Analysis.PDE.halfDisk_oblique_gradient_bound`: oblique-boundary gradient bound on an
  arbitrary half-disk `D⁺(x₀, R)` under arbitrary drift bound `M`.
* `PaperLib.Analysis.PDE.unitHalfDisk_oblique_gradient_bound`: unit-half-disk small-drift
  corollary.

## References

* I. N. Vekua, *Generalized Analytic Functions*, Pergamon Press / Addison--Wesley, 1962,
  Chapter III, § 4.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Chapter 6.
* Jules Flin, *Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided
  Reflections*, arXiv:2604.27951 (2026) (CC BY 4.0). -/

open scoped Topology
open MeasureTheory Metric Filter Set

namespace PaperLib.Analysis.PDE

public section

/-! ### Explicit `C¹` radial polynomial averaging kernel -/

/-- Explicit `C¹` radial polynomial averaging kernel `φ₁(z) = (3 / π) * max(0, 1 - ‖z‖²)²` on `ℂ`,
supported in the closed unit disk and normalized to unit planar integral. -/
@[expose] noncomputable def polyRadialKernel (z : ℂ) : ℝ :=
  (3 / Real.pi) * (max 0 (1 - ‖z‖ ^ 2)) ^ 2

private lemma finrank_real_complex : Module.finrank ℝ ℂ = 2 := by
  rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma hasDerivAt_max_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 (1 - s)) ^ 2) (-2 * max 0 (1 - t)) t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * max 0 (1 - t)) t := by
      have h2 := h1.pow 2; rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t)]
      convert h2 using 1; ring
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 1)
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s)])
  · simp only [sub_self, max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨ε, hε, fun δ hδ hne ↦ ?_⟩
    simp only [mem_compl_iff, mem_singleton_iff] at hne; rw [dist_zero_right] at hδ ⊢
    simp only [smul_eq_mul, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, show (1 : ℝ) - (1 + δ) = -δ by ring, norm_mul, norm_inv,
      Real.norm_eq_abs, abs_pow]
    have hmax : |max 0 (-δ)| ≤ |δ| := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg δ) (by rw [← abs_neg]; exact le_abs_self (-δ))
    calc |δ|⁻¹ * |max 0 (-δ)| ^ 2 ≤ |δ|⁻¹ * |δ| ^ 2 := by gcongr
      _ = |δ| := by field_simp [abs_ne_zero.mpr hne]
      _ < ε := by simpa [Real.norm_eq_abs] using hδ
  · rw [max_eq_left (by linarith : 1 - t ≤ 0), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hgt] with s (hs : 1 < s)
      rw [max_eq_left (by linarith : 1 - s ≤ 0)]; ring)

private lemma hasFDerivAt_polyRadialKernel (z : ℂ) :
    HasFDerivAt polyRadialKernel
      (((3 / Real.pi) * (-2 * max 0 (1 - ‖z‖ ^ 2))) •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z := by
  have hnorm_fd : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    rw [show (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2 by
      ext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring]
    have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
      simpa [Function.comp_def, Complex.reCLM_apply, pow_one] using
        (hasDerivAt_pow 2 z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
      simpa [Function.comp_def, Complex.imCLM_apply, pow_one] using
        (hasDerivAt_pow 2 z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
    exact hre.add him
  have hcomp := ((hasDerivAt_max_sq (‖z‖ ^ 2)).comp_hasFDerivAt z hnorm_fd).const_mul (3 / Real.pi)
  change HasFDerivAt polyRadialKernel _ z at hcomp
  convert hcomp using 1; ext v; simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring

/-- The radial polynomial kernel `polyRadialKernel` is `C¹` on `ℂ`. -/
theorem contDiff_polyRadialKernel : ContDiff ℝ 1 polyRadialKernel := by
  have hh : ContDiff ℝ 1 (fun t : ℝ ↦ (max 0 (1 - t)) ^ 2) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_max_sq t).differentiableAt, by
      rw [show deriv (fun t : ℝ ↦ (max 0 (1 - t)) ^ 2) = fun t ↦ -2 * max 0 (1 - t) by
        ext t; exact (hasDerivAt_max_sq t).deriv]; fun_prop⟩
  have hsq : ContDiff ℝ 1 (fun z : ℂ ↦ ‖z‖ ^ 2) := by
    rw [show (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ Complex.reCLM z ^ 2 + Complex.imCLM z ^ 2 by
      ext z; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  exact contDiff_const.mul (hh.comp hsq)

/-- The radial polynomial kernel `polyRadialKernel` is everywhere nonnegative. -/
theorem polyRadialKernel_nonneg (z : ℂ) : 0 ≤ polyRadialKernel z :=
  mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _)

/-- The radial polynomial kernel `polyRadialKernel` vanishes outside the open unit disk. -/
theorem polyRadialKernel_eq_zero_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    polyRadialKernel z = 0 := by
  unfold polyRadialKernel; rw [max_eq_left (by nlinarith : 1 - ‖z‖ ^ 2 ≤ 0)]; ring

/-- Pointwise upper bound `polyRadialKernel z ≤ 1`. -/
theorem polyRadialKernel_le_one (z : ℂ) : polyRadialKernel z ≤ 1 := by
  unfold polyRadialKernel
  have hmax : max 0 (1 - ‖z‖ ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith [norm_nonneg z])
  have hsq : (max 0 (1 - ‖z‖ ^ 2)) ^ 2 ≤ 1 := by nlinarith [le_max_left 0 (1 - ‖z‖ ^ 2)]
  have hpi : (3 : ℝ) / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.pi_gt_three.le
  calc (3 / Real.pi) * (max 0 (1 - ‖z‖ ^ 2)) ^ 2 ≤ (3 / Real.pi) * 1 := by gcongr
    _ ≤ 1 := by linarith

/-- Coordinate partial derivative bounds `|∂_x φ₁(z)| ≤ 4` and `|∂_y φ₁(z)| ≤ 4`. -/
theorem polyRadialKernel_fderiv_bounds (z : ℂ) :
    |fderiv ℝ polyRadialKernel z 1| ≤ 4 ∧ |fderiv ℝ polyRadialKernel z Complex.I| ≤ 4 := by
  have hfd := (hasFDerivAt_polyRadialKernel z).fderiv
  have h1 : fderiv ℝ polyRadialKernel z 1 = -(12 / Real.pi) * z.re * max 0 (1 - ‖z‖ ^ 2) := by
    rw [hfd]; simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring
  have hI : fderiv ℝ polyRadialKernel z Complex.I =
      -(12 / Real.pi) * z.im * max 0 (1 - ‖z‖ ^ 2) := by
    rw [hfd]; simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring
  have hpi : (12 : ℝ) / Real.pi ≤ 4 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hbd : ∀ c : ℝ, |c| ≤ ‖z‖ → |-(12 / Real.pi) * c * max 0 (1 - ‖z‖ ^ 2)| ≤ 4 := fun c hc ↦ by
    by_cases hz : 1 ≤ ‖z‖
    · rw [max_eq_left (by nlinarith : 1 - ‖z‖ ^ 2 ≤ 0)]; simp
    · push Not at hz; have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [max_eq_right h0, abs_mul, abs_mul, abs_neg,
        abs_of_pos (div_pos (by norm_num) Real.pi_pos), abs_of_nonneg h0]
      have hc1 : |c| ≤ 1 := hc.trans hz.le
      have h1z : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      calc 12 / Real.pi * |c| * (1 - ‖z‖ ^ 2) ≤ 4 * 1 * 1 := by gcongr
        _ = 4 := by ring
  exact ⟨h1 ▸ hbd z.re (Complex.abs_re_le_norm z), hI ▸ hbd z.im (Complex.abs_im_le_norm z)⟩

private lemma holomorphic_polyRadialKernel_average_unit {U : Set ℂ}
    (hsub : Metric.closedBall (0 : ℂ) 1 ⊆ U) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U) :
    ∫ w : ℂ, polyRadialKernel w • G w = G 0 := by
  rw [← Complex.integral_comp_polarCoord_symm (fun w : ℂ ↦ polyRadialKernel w • G w)]
  have hnorm_pol : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ‖Complex.polarCoord.symm p‖ = p.1 := fun ⟨r, θ⟩ hr ↦ by
    have hcs : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1 := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      exact Complex.norm_exp_ofReal_mul_I θ
    simp only [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, hcs, mul_one]
  have hsub_rect : Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact Set.prod_mono (fun r hr ↦ hr.1) Subset.rfl
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (by rw [polarCoord_target]; exact (measurableSet_Ioi.prod measurableSet_Ioo).nullMeasurableSet)
    hsub_rect (Filter.Eventually.of_forall fun ⟨r, θ⟩ ⟨hp, hnot⟩ ↦ by
      rw [polarCoord_target] at hp
      have hr1 : 1 ≤ r := by by_contra hlt; push Not at hlt; exact hnot ⟨⟨hp.1, hlt⟩, hp.2⟩
      rw [polyRadialKernel_eq_zero_of_one_le (by rw [hnorm_pol (r, θ) hp.1.le]; exact hr1),
        zero_smul, smul_zero])]
  have hsymm_c : Continuous (fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ)) := by
    rw [show (fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ)) =
        fun p ↦ (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) by
      ext p; exact Complex.polarCoord_symm_apply p]; fun_prop
  have hint_rect : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • polyRadialKernel (Complex.polarCoord.symm p) • G (Complex.polarCoord.symm p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((continuous_fst.continuousOn.smul
      ((contDiff_polyRadialKernel.continuous.comp hsymm_c).continuousOn.smul
        (hG.continuousOn.comp hsymm_c.continuousOn fun ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, _⟩ ↦
          hsub (by rw [mem_closedBall, dist_zero_right, hnorm_pol (r, θ) hr0]; exact hr1))))
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_rect]
  have hinner : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      r • polyRadialKernel (Complex.polarCoord.symm (r, θ)) •
        G (Complex.polarCoord.symm (r, θ)) = (6 * r * (1 - r ^ 2) ^ 2) • G 0 := by
    intro r ⟨hr0, hr1⟩
    have hker : ∀ θ : ℝ, polyRadialKernel (Complex.polarCoord.symm (r, θ)) =
        (3 / Real.pi) * (1 - r ^ 2) ^ 2 := fun θ ↦ by
      unfold polyRadialKernel
      rw [hnorm_pol (r, θ) hr0.le, max_eq_right (by nlinarith : 0 ≤ 1 - r ^ 2)]
    have hcm : ∀ θ : ℝ, (Complex.polarCoord.symm (r, θ) : ℂ) = circleMap 0 r θ := fun θ ↦ by
      rw [Complex.polarCoord_symm_apply, circleMap, zero_add]; dsimp only
      rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    simp_rw [hker, hcm, ← mul_smul]
    rw [integral_smul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      show ∫ θ in (-Real.pi)..Real.pi, G (circleMap 0 r θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), G (circleMap 0 r θ) by
        simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
          ((periodic_circleMap 0 r).comp G).intervalIntegral_add_eq (-Real.pi) 0]
    have havg : Real.circleAverage G 0 r = G 0 := DiffContOnCl.circleAverage (by
      rw [abs_of_pos hr0]; have hcb := (closedBall_subset_closedBall hr1.le).trans hsub
      exact ⟨hG.mono (ball_subset_closedBall.trans hcb),
        hG.continuousOn.mono (closure_ball_subset_closedBall.trans hcb)⟩)
    rw [Real.circleAverage_def] at havg; have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), G (circleMap 0 r θ) = (2 * Real.pi) • G 0 by
      rw [← havg, smul_smul, mul_inv_cancel₀ h2pi, one_smul], smul_smul]
    congr 1; field_simp [Real.pi_pos.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_smul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(1 - s ^ 2) ^ 3) (6 * r * (1 - r ^ 2) ^ 2) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * r)) r := by
      convert (hasDerivAt_pow 2 r).const_sub (1 : ℝ) using 1; ring
    convert (h1.pow 3).neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun r : ℝ ↦ 6 * r * (1 - r ^ 2) ^ 2)).intervalIntegrable _ _)]
  norm_num

/-- Holomorphic mean-value identity for the rescaled radial polynomial kernel
`φ_{z₀, d}(z) = d⁻² φ₁((z - z₀) / d)`: every function holomorphic on a set containing
`closedBall z₀ d` equals its `φ_{z₀, d}`-average. -/
theorem holomorphic_polyRadialKernel_average (z₀ : ℂ) {d : ℝ} (hd : 0 < d) {U : Set ℂ}
    (hsub : Metric.closedBall z₀ d ⊆ U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
    ∫ z : ℂ, ((d ^ 2)⁻¹ * polyRadialKernel ((z - z₀) / (d : ℂ))) • F z = F z₀ := by
  let G : ℂ → ℂ := fun w ↦ F (z₀ + (d : ℂ) * w)
  have hV_sub : closedBall (0 : ℂ) 1 ⊆ (fun w : ℂ ↦ z₀ + (d : ℂ) * w) ⁻¹' U := fun w hw ↦
    hsub (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd]; rw [mem_closedBall, dist_zero_right] at hw; nlinarith)
  have hG_diff : DifferentiableOn ℂ G ((fun w : ℂ ↦ z₀ + (d : ℂ) * w) ⁻¹' U) :=
    hF.comp ((differentiable_const z₀).add
      ((differentiable_const (d : ℂ)).mul differentiable_id)).differentiableOn fun _ hw ↦ hw
  have h1 : ∫ z : ℂ, ((d ^ 2)⁻¹ * polyRadialKernel ((z - z₀) / (d : ℂ))) • F z =
      (d ^ 2)⁻¹ • ∫ u : ℂ, polyRadialKernel (u / (d : ℂ)) • F (z₀ + u) := by
    simp_rw [mul_smul]; rw [integral_smul]; congr 1
    rw [← integral_add_left_eq_self (fun z : ℂ ↦ polyRadialKernel ((z - z₀) / (d : ℂ)) • F z) z₀]
    simp [add_sub_cancel_left]
  have hsc := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂ))
    (fun u : ℂ ↦ polyRadialKernel (u / (d : ℂ)) • F (z₀ + u)) d (hR := hd.le)
  rw [finrank_real_complex] at hsc
  rw [h1, ← hsc, show (fun w : ℂ ↦ polyRadialKernel ((d • w) / (d : ℂ)) • F (z₀ + d • w)) =
      fun w ↦ polyRadialKernel w • G w by
    ext w; simp only [G, Complex.real_smul,
      mul_div_cancel_left₀ w (Complex.ofReal_ne_zero.mpr hd.ne')],
    holomorphic_polyRadialKernel_average_unit hV_sub hG_diff]; simp [G]

/-- Unit normalization of the radial polynomial kernel: `∫ z : ℂ, polyRadialKernel z = 1`. -/
theorem integral_polyRadialKernel : ∫ z : ℂ, polyRadialKernel z = 1 := by
  have h := holomorphic_polyRadialKernel_average 0 zero_lt_one (subset_univ _)
    (differentiableOn_const (1 : ℂ))
  simp only [one_pow, inv_one, one_mul, sub_zero, Complex.ofReal_one, div_one,
    Complex.real_smul, mul_one] at h
  have hre := congr_arg Complex.re h
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM] at hre
  · simpa using hre
  · exact ((Complex.continuous_ofReal.comp
      contDiff_polyRadialKernel.continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).integrable_of_forall_notMem_eq_zero fun z hz ↦ by
        rw [mem_closedBall, dist_zero_right, not_le] at hz
        simp [polyRadialKernel_eq_zero_of_one_le hz.le]

/-! ### Shared private helpers: rescaled kernels, Vekua coefficients, IBP, and absorption -/

private abbrev driftPDE (mu1 mu2 : ℝ) (v : ℝ × ℝ → ℝ) (x y : ℝ) : Prop :=
  (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, y)) s) x +
    deriv (fun s ↦ deriv (fun r ↦ v (x, r)) s) y) -
    mu1 * deriv (fun r ↦ v (r, y)) x + mu2 * deriv (fun r ↦ v (x, r)) y = 0

private noncomputable abbrev cGrad (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((fderiv ℝ v p (1, 0) : ℝ) : ℂ) - ((fderiv ℝ v p (0, 1) : ℝ) : ℂ) * Complex.I

private noncomputable def rescaledKernel (z₀ : ℂ) (d : ℝ) (z : ℂ) : ℝ :=
  (d ^ 2)⁻¹ * polyRadialKernel ((z - z₀) / (d : ℂ))

private lemma contDiff_rescaledKernel (z₀ : ℂ) (d : ℝ) : ContDiff ℝ 1 (rescaledKernel z₀ d) :=
  contDiff_const.mul (contDiff_polyRadialKernel.comp ((contDiff_id.sub contDiff_const).div_const _))

private lemma rescaledKernel_nonneg (z₀ : ℂ) (d : ℝ) (z : ℂ) : 0 ≤ rescaledKernel z₀ d z :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) (polyRadialKernel_nonneg _)

private lemma rescaledKernel_eq_zero_of_not_mem (z₀ : ℂ) {d : ℝ} (hd : 0 < d) {z : ℂ}
    (hz : z ∉ closedBall z₀ d) : rescaledKernel z₀ d z = 0 := by
  rw [mem_closedBall, dist_eq_norm, not_le] at hz
  have hge : 1 ≤ ‖(z - z₀) / (d : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, one_le_div hd]; exact hz.le
  simp [rescaledKernel, polyRadialKernel_eq_zero_of_one_le hge]

private lemma fderiv_rescaledKernel_eq_zero_of_not_mem (z₀ : ℂ) {d : ℝ} (hd : 0 < d) {z : ℂ}
    (hz : z ∉ closedBall z₀ d) : fderiv ℝ (rescaledKernel z₀ d) z = 0 :=
  (Filter.EventuallyEq.fderiv_eq (by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with u hu
    exact rescaledKernel_eq_zero_of_not_mem z₀ hd hu)).trans (hasFDerivAt_const (0 : ℝ) z).fderiv

private lemma rescaledKernel_le (z₀ : ℂ) (d : ℝ) (z : ℂ) : rescaledKernel z₀ d z ≤ (d ^ 2)⁻¹ :=
  (mul_le_mul_of_nonneg_left (polyRadialKernel_le_one _)
    (inv_nonneg.mpr (sq_nonneg d))).trans_eq (mul_one _)

private lemma rescaledKernel_grad_norm_le (z₀ : ℂ) {d : ℝ} (hd : 0 < d) (z : ℂ) :
    ‖(fderiv ℝ (rescaledKernel z₀ d) z 1 : ℂ) -
        (fderiv ℝ (rescaledKernel z₀ d) z Complex.I : ℂ) * Complex.I‖ ≤ 8 / d ^ 3 := by
  let L : ℂ →L[ℝ] ℂ := (d⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have haff : HasFDerivAt (fun w : ℂ ↦ (w - z₀) / (d : ℂ)) L z := by
    rw [show (fun w : ℂ ↦ (w - z₀) / (d : ℂ)) = fun w : ℂ ↦ d⁻¹ • (w - z₀) by
      ext w; simp [div_eq_inv_mul, Complex.real_smul]]
    exact ((hasFDerivAt_id z).sub_const z₀).const_smul d⁻¹
  have hcomp : HasFDerivAt (rescaledKernel z₀ d)
      ((d ^ 2)⁻¹ • ((fderiv ℝ polyRadialKernel ((z - z₀) / (d : ℂ))).comp L)) z :=
    (((contDiff_polyRadialKernel.differentiable one_ne_zero
      ((z - z₀) / (d : ℂ))).hasFDerivAt.comp z haff).const_mul (d ^ 2)⁻¹)
  have heval : ∀ v : ℂ, |fderiv ℝ (rescaledKernel z₀ d) z v| =
      (d ^ 3)⁻¹ * |fderiv ℝ polyRadialKernel ((z - z₀) / (d : ℂ)) v| := fun v ↦ by
    rw [hcomp.fderiv]; simp only [smul_apply, ContinuousLinearMap.comp_apply, L,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [show (d ^ 2)⁻¹ * (d⁻¹ * fderiv ℝ polyRadialKernel ((z - z₀) / (d : ℂ)) v) =
      (d ^ 3)⁻¹ * fderiv ℝ polyRadialKernel ((z - z₀) / (d : ℂ)) v by field_simp [hd.ne'],
      abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hd 3))]
  obtain ⟨hb1, hbI⟩ := polyRadialKernel_fderiv_bounds ((z - z₀) / (d : ℂ))
  have hbd : ∀ v : ℂ, |fderiv ℝ polyRadialKernel ((z - z₀) / (d : ℂ)) v| ≤ 4 →
      |fderiv ℝ (rescaledKernel z₀ d) z v| ≤ 4 / d ^ 3 := fun v hv ↦ by
    rw [heval v]
    exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (pow_pos hd 3).le)).trans_eq (by ring)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact (add_le_add (hbd 1 hb1) (hbd Complex.I hbI)).trans_eq (by ring)

private lemma integral_rescaledKernel (z₀ : ℂ) {d : ℝ} (hd : 0 < d) :
    ∫ z : ℂ, rescaledKernel z₀ d z = 1 := by
  have h1 : ∫ z : ℂ, rescaledKernel z₀ d z =
      (d ^ 2)⁻¹ * ∫ u : ℂ, polyRadialKernel (u / (d : ℂ)) := by
    unfold rescaledKernel; rw [integral_const_mul]; congr 1
    rw [← integral_add_left_eq_self (fun z : ℂ ↦ polyRadialKernel ((z - z₀) / (d : ℂ))) z₀]
    simp [add_sub_cancel_left]
  have hsc := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂ))
    (fun u : ℂ ↦ polyRadialKernel (u / (d : ℂ))) d (hR := hd.le)
  rw [finrank_real_complex, smul_eq_mul] at hsc
  rw [h1, ← hsc, show (fun w : ℂ ↦ polyRadialKernel ((d • w) / (d : ℂ))) = polyRadialKernel by
    ext w; simp [Complex.real_smul, mul_div_cancel_left₀ w (Complex.ofReal_ne_zero.mpr hd.ne')]]
  exact integral_polyRadialKernel

private lemma measurable_indicator_of_continuousOn_open {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : ContinuousOn f U) : Measurable (U.indicator f) := by
  classical
  refine measurable_of_isOpen fun s hs ↦ ?_
  rw [show U.indicator f ⁻¹' s = (U ∩ f ⁻¹' s) ∪ (Uᶜ ∩ if (0 : ℂ) ∈ s then univ else ∅) by
    ext z; by_cases hz : z ∈ U <;> simp [Set.indicator, hz]]
  exact (hf.isOpen_inter_preimage hU hs).measurableSet.union
    (hU.measurableSet.compl.inter (by split_ifs <;> simp))

private noncomputable def vekuaCoeff (lam u : ℂ) (H : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical exact if H z = 0 then (1 / 2 : ℂ) * lam else (1 / 2 : ℂ) * lam +
    (1 / 2 : ℂ) * (starRingEnd ℂ lam * u ^ 2) * (starRingEnd ℂ (H z) / H z)

private lemma measurable_vekuaCoeff (lam u : ℂ) {H : ℂ → ℂ} (hH : Measurable H) :
    Measurable (vekuaCoeff lam u H) := by
  classical exact Measurable.ite (measurableSet_eq_fun hH measurable_const) measurable_const
              (measurable_const.add
                (measurable_const.mul ((Complex.conjCLE.continuous.measurable.comp hH).div hH)))

private lemma norm_vekuaCoeff_le {lam u : ℂ} (hu : ‖u‖ = 1) (H : ℂ → ℂ) (z : ℂ) :
    ‖vekuaCoeff lam u H z‖ ≤ ‖lam‖ := by
  classical unfold vekuaCoeff; by_cases h0 : H z = 0
  · simp only [h0, ↓reduceIte, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
    linarith [norm_nonneg lam]
  · simp only [h0, ↓reduceIte]
    refine (norm_add_le _ _).trans (by
      simp only [norm_mul, norm_div, norm_pow, hu, one_pow, mul_one, Complex.norm_conj,
        norm_one, Complex.norm_ofNat, div_self (norm_ne_zero_iff.mpr h0)]; linarith)

private lemma two_mul_vekuaCoeff_mul (lam u : ℂ) (H : ℂ → ℂ) (z : ℂ) :
    2 * vekuaCoeff lam u H z * H z =
      lam * H z + (starRingEnd ℂ lam * u ^ 2) * starRingEnd ℂ (H z) := by
  classical
  unfold vekuaCoeff; by_cases h0 : H z = 0 <;> simp [h0]; field_simp [h0]

private lemma uniqueDiffOn_halfDisk :
    UniqueDiffOn ℝ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1} := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.2} := fun x hx y hy a b ha hb _ ↦ by
    change 0 ≤ (a • x + b • y).2; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [show (0 : ℝ) ≤ x.2 from hx, show (0 : ℝ) ≤ y.2 from hy]
  have hint : (interior {p : ℝ × ℝ | 0 ≤ p.2}).Nonempty :=
    ⟨(0, 1), interior_maximal (fun p hp ↦ show (0 : ℝ) ≤ p.2 from le_of_lt hp)
      (isOpen_lt continuous_const continuous_snd) (by norm_num)⟩
  simpa [Set.inter_def] using (uniqueDiffOn_convex hconv hint).inter
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)

private lemma setIntegral_complex_eq_realProd {S : Set ℂ} {T : Set (ℝ × ℝ)}
    (hpre : Complex.measurableEquivRealProd ⁻¹' T = S) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f T volume) :
    IntegrableOn (fun z : ℂ ↦ f (z.re, z.im)) S volume ∧
      ∫ z in S, f (z.re, z.im) = ∫ p in T, f p := by
  rw [← hpre]
  exact ⟨(Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hf,
    Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding f T⟩

private lemma continuous_integrable_of_supp {Ω K : Set ℂ} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hK_sub : K ⊆ Ω) {F : ℂ → ℂ} (hF : ContinuousOn F Ω) (hF0 : ∀ z ∉ K, F z = 0) :
    Continuous F ∧ Integrable F volume := by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun z ↦ by
    by_cases hz : z ∈ Ω
    · exact (hF z hz).continuousAt (hΩ.mem_nhds hz)
    · exact continuousAt_const.congr (Filter.EventuallyEq.symm (by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun h ↦ hz (hK_sub h))] with u hu
        exact hF0 u hu))
  exact ⟨hcont,
    (hcont.continuousOn.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero hF0⟩

private lemma ibp_rescaledKernel_halfDisk (a : ℝ) (ha1 : a ≤ 1) (w₀ : ℂ) {d : ℝ} (hd : 0 < d)
    (hsub1 : closedBall w₀ d ⊆ ball (0 : ℂ) 1) {v : ℝ × ℝ → ℝ}
    (hv_c1 : ContDiffOn ℝ 1 v {p : ℝ × ℝ | a ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}) :
    ∫ z in {z : ℂ | a < z.im}, (rescaledKernel w₀ d z : ℂ) * cGrad v (z.re, z.im) =
      -(∫ z in {z : ℂ | a < z.im},
          ((fderiv ℝ (rescaledKernel w₀ d) z 1 : ℂ) -
            (fderiv ℝ (rescaledKernel w₀ d) z Complex.I : ℂ) * Complex.I) * (v (z.re, z.im) : ℂ)) +
        Complex.I * ∫ x : ℝ, (rescaledKernel w₀ d ((x : ℂ) + (a : ℂ) * Complex.I) : ℂ) *
          (v (x, a) : ℂ) := by
  let ψC : ℂ → ℂ := fun z ↦ (rescaledKernel w₀ d z : ℂ)
  let vC : ℂ → ℂ := fun z ↦ (v (z.re, z.im) : ℂ)
  have hmaps : MapsTo (fun z : ℂ ↦ (z.re, z.im)) (ball (0 : ℂ) 1 ∩ {z : ℂ | a ≤ z.im})
      {p : ℝ × ℝ | a ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1} := fun z ⟨hzb, hzi⟩ ↦ by
    rw [mem_ball, dist_zero_right] at hzb
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    exact ⟨show a ≤ z.im from hzi, by change z.re ^ 2 + z.im ^ 2 < 1; nlinarith [norm_nonneg z]⟩
  have hψC_tsupp : tsupport ψC ⊆ closedBall w₀ d := closure_minimal (fun z hz ↦ by
    by_contra hn; exact hz (by simp [ψC, rescaledKernel_eq_zero_of_not_mem w₀ hd hn]))
    isClosed_closedBall
  have h := wirtinger_ibp_halfBall a ha1 (-Complex.I)
    (Complex.ofRealCLM.contDiff.comp (contDiff_rescaledKernel w₀ d))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w₀ d)
      ((subset_tsupport ψC).trans hψC_tsupp))
    (hψC_tsupp.trans hsub1)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hv_c1.comp Complex.equivRealProdCLM.contDiff.contDiffOn hmaps))
  have hS_m : MeasurableSet {z : ℂ | a < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hL : ∫ z in {z : ℂ | a < z.im},
        (fderiv ℝ ψC z 1 + (-Complex.I) * fderiv ℝ ψC z Complex.I) * vC z =
      ∫ z in {z : ℂ | a < z.im}, ((fderiv ℝ (rescaledKernel w₀ d) z 1 : ℂ) -
        (fderiv ℝ (rescaledKernel w₀ d) z Complex.I : ℂ) * Complex.I) * (v (z.re, z.im) : ℂ) :=
    setIntegral_congr_fun hS_m fun z _ ↦ by
      have hf : HasFDerivAt ψC (Complex.ofRealCLM.comp (fderiv ℝ (rescaledKernel w₀ d) z)) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z
          ((contDiff_rescaledKernel w₀ d).differentiable one_ne_zero z).hasFDerivAt
      rw [hf.fderiv]; simp only [vC, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]; ring
  have hopen_pp : IsOpen {p : ℝ × ℝ | a < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1} :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have hR : ∫ z in {z : ℂ | a < z.im},
        ψC z * (fderiv ℝ vC z 1 + (-Complex.I) * fderiv ℝ vC z Complex.I) =
      ∫ z in {z : ℂ | a < z.im}, (rescaledKernel w₀ d z : ℂ) * cGrad v (z.re, z.im) :=
    setIntegral_congr_fun hS_m fun z (hz : a < z.im) ↦ by
      by_cases hzb : z ∈ ball (0 : ℂ) 1
      · have hmem : {p : ℝ × ℝ | a ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1} ∈ 𝓝 (z.re, z.im) :=
          Filter.mem_of_superset (hopen_pp.mem_nhds ⟨hz, (hmaps ⟨hzb, le_of_lt hz⟩).2⟩)
            fun q hq ↦ ⟨le_of_lt hq.1, hq.2⟩
        have hv_at : DifferentiableAt ℝ v (Complex.equivRealProdCLM z) :=
          (hv_c1.differentiableOn one_ne_zero _ (hmaps ⟨hzb, le_of_lt hz⟩)).differentiableAt hmem
        have hf : HasFDerivAt vC (Complex.ofRealCLM.comp
            ((fderiv ℝ v (Complex.equivRealProdCLM z)).comp
            Complex.equivRealProdCLM.toContinuousLinearMap)) z :=
          Complex.ofRealCLM.hasFDerivAt.comp z
            (hv_at.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt)
        rw [hf.fderiv]; simp only [ψC, cGrad, ContinuousLinearMap.comp_apply,
          Complex.equivRealProdCLM_apply, Complex.ofRealCLM_apply]
        have h1 : Complex.equivRealProdCLM.toContinuousLinearMap (1 : ℂ) = (1, 0) := by
          ext <;> simp [Complex.equivRealProdCLM_apply]
        have hI : Complex.equivRealProdCLM.toContinuousLinearMap Complex.I = (0, 1) := by
          ext <;> simp [Complex.equivRealProdCLM_apply]
        rw [h1, hI]; ring
      · simp [ψC, rescaledKernel_eq_zero_of_not_mem w₀ hd (fun hm ↦ hzb (hsub1 hm))]
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.equivRealProdCLM_apply] at h
  dsimp only [ψC, vC] at hL hR
  rw [hL, hR] at h
  simp_rw [show ∀ x : ℝ, (v (((x : ℂ) + (a : ℂ) * Complex.I).re,
        ((x : ℂ) + (a : ℂ) * Complex.I).im) : ℂ) = (v (x, a) : ℂ) from
    fun x ↦ by simp] at h
  linear_combination h

private lemma integral_rescaledKernel_grad_v_le {S : Set ℂ} (hS : IsOpen S)
    (w₀ : ℂ) {d : ℝ} (hd : 0 < d) {v : ℝ × ℝ → ℝ}
    (hv_cont : ContinuousOn (fun z : ℂ ↦ v (z.re, z.im)) S)
    (hv_int : IntegrableOn (fun z : ℂ ↦ |v (z.re, z.im)|) S volume) :
    ‖∫ z in S, ((fderiv ℝ (rescaledKernel w₀ d) z 1 : ℂ) -
        (fderiv ℝ (rescaledKernel w₀ d) z Complex.I : ℂ) * Complex.I) * (v (z.re, z.im) : ℂ)‖ ≤
      (8 * ∫ z in S, |v (z.re, z.im)|) / d ^ 3 := by
  have hpt : ∀ z : ℂ, ‖((fderiv ℝ (rescaledKernel w₀ d) z 1 : ℂ) -
      (fderiv ℝ (rescaledKernel w₀ d) z Complex.I : ℂ) * Complex.I) * (v (z.re, z.im) : ℂ)‖ ≤
      (8 / d ^ 3) * |v (z.re, z.im)| := fun z ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (rescaledKernel_grad_norm_le w₀ hd z) (abs_nonneg _)
  have hm : ContinuousOn (fun z : ℂ ↦ ((fderiv ℝ (rescaledKernel w₀ d) z 1 : ℂ) -
      (fderiv ℝ (rescaledKernel w₀ d) z Complex.I : ℂ) * Complex.I) * (v (z.re, z.im) : ℂ)) S :=
    (((Complex.ofRealCLM.continuous.comp
        (((contDiff_rescaledKernel w₀ d).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).sub
      ((Complex.ofRealCLM.continuous.comp
        (((contDiff_rescaledKernel w₀ d).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).mul continuous_const)).continuousOn.mul
      (Complex.ofRealCLM.continuous.comp_continuousOn hv_cont))
  have hint := (hv_int.const_mul (8 / d ^ 3)).mono' (hm.norm.aestronglyMeasurable hS.measurableSet)
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt z)
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hint (hv_int.const_mul _) hpt).trans_eq (by rw [integral_const_mul]; ring))

private lemma weighted_absorption_of_bersVekua {q H : ℂ → ℂ}
    (hq_meas : Measurable q) (hq_supp : Function.support q ⊆ closedBall (0 : ℂ) 1)
    (hq_bd : ∀ z : ℂ, ‖q z‖ ≤ 1 / 300) (hH_cont : ContinuousOn H (ball (0 : ℂ) 1))
    (hF_holo : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (-TauCeti.cauchyTransform q z) * H z) (ball (0 : ℂ) 1))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (havg_bd : ∀ z₀ : ℂ, ∀ d : ℝ, 0 < d → d ≤ 1 → closedBall z₀ d ⊆ ball (0 : ℂ) 1 →
      ‖∫ z : ℂ, rescaledKernel z₀ d z • H z‖ ≤ M₀ / d ^ 3) :
    ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) ^ 3 * ‖H z‖ ≤ 12 * M₀ := by
  let s : ℂ → ℂ := TauCeti.cauchyTransform q
  let F : ℂ → ℂ := fun z ↦ Complex.exp (-s z) * H z
  have hs_bd : ∀ z : ℂ, ‖s z‖ ≤ 1 / 100 := fun z ↦ by
    linarith [(PaperLib.PDE.cauchyTransform_norm_le_of_bounded zero_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 300) hq_meas hq_supp hq_bd z).2]
  have hs_cont : Continuous s :=
    PaperLib.PDE.continuous_cauchyTransform_of_bounded zero_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 300) hq_meas hq_supp hq_bd
  have hexp_le : ∀ z : ℂ, ‖Complex.exp (s z)‖ ≤ 11 / 10 := fun z ↦ by
    rw [Complex.norm_exp]
    have hb := Real.exp_bound (x := (1 / 100 : ℝ)) (by norm_num) (n := 1) one_pos
    norm_num at hb
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm (s z)).trans (hs_bd z))).trans
      (by linarith [(abs_le.mp hb).2])
  have hexp_sub : ∀ z : ℂ, ‖Complex.exp (-s z) - 1‖ ≤ 1 / 50 := fun z ↦ by
    have h2 := Complex.norm_exp_sub_one_le (x := -s z) (by rw [norm_neg]; linarith [hs_bd z])
    rw [norm_neg] at h2; linarith [hs_bd z]
  have hcut : ∀ r : ℝ, 0 < r → r < 1 →
      ∀ z ∈ closedBall (0 : ℂ) r, (r - ‖z‖) ^ 3 * ‖H z‖ ≤ 12 * M₀ := by
    intro r hr0 hr1
    let W : ℂ → ℝ := fun z ↦ (r - ‖z‖) ^ 3 * ‖H z‖
    have hW_cont : ContinuousOn W (closedBall (0 : ℂ) r) :=
      ((continuous_const.sub continuous_norm).pow 3).continuousOn.mul
        (hH_cont.norm.mono fun z hz ↦ by
          rw [mem_closedBall, dist_zero_right] at hz; rw [mem_ball, dist_zero_right]; linarith)
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
      ⟨0, mem_closedBall_self hr0.le⟩ hW_cont
    set K : ℝ := W z₀
    have hK_le : K ≤ 12 * M₀ := by
      by_cases hK0 : K ≤ 0
      · linarith
      push Not at hK0
      have hz₀_lt : ‖z₀‖ < r := by
        rw [mem_closedBall, dist_zero_right] at hz₀_mem
        refine lt_of_le_of_ne hz₀_mem fun heq ↦ ?_; have : K = 0 := by simp [K, W, heq]
        linarith
      set d : ℝ := (r - ‖z₀‖) / 2 with hd_def
      have hd_pos : 0 < d := by linarith [hd_def]
      have hd_le1 : d ≤ 1 := by linarith [hd_def, norm_nonneg z₀]
      have hballr : closedBall z₀ d ⊆ ball (0 : ℂ) r := fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball, dist_zero_right]
        have htri := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at htri; linarith [hd_def]
      have hball1 : closedBall z₀ d ⊆ ball (0 : ℂ) 1 := hballr.trans fun z hz ↦ by
        rw [mem_ball, dist_zero_right] at hz ⊢; linarith
      have hH_bd : ∀ z ∈ closedBall z₀ d, ‖H z‖ ≤ K / d ^ 3 := fun z hz ↦ by
        have hW_le := hz₀_max (ball_subset_closedBall (hballr hz))
        rw [mem_closedBall, dist_eq_norm] at hz
        have htri := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at htri
        have hd_le' : d ≤ r - ‖z‖ := by linarith [hd_def]
        rw [le_div_iff₀ (pow_pos hd_pos 3)]
        calc ‖H z‖ * d ^ 3 = d ^ 3 * ‖H z‖ := by ring
          _ ≤ (r - ‖z‖) ^ 3 * ‖H z‖ := by gcongr
          _ ≤ K := hW_le
      have hmvp : ∫ z : ℂ, rescaledKernel z₀ d z • F z = F z₀ :=
        holomorphic_polyRadialKernel_average z₀ hd_pos hball1 hF_holo
      have hint1 : Integrable (fun z : ℂ ↦ rescaledKernel z₀ d z • H z) volume :=
        (continuous_integrable_of_supp isOpen_ball (isCompact_closedBall z₀ d) hball1
          ((contDiff_rescaledKernel z₀ d).continuous.continuousOn.smul hH_cont)
          fun z hz ↦ by simp [rescaledKernel_eq_zero_of_not_mem z₀ hd_pos hz]).2
      have hint2 : Integrable
          (fun z : ℂ ↦ rescaledKernel z₀ d z • ((Complex.exp (-s z) - 1) * H z)) volume :=
        (continuous_integrable_of_supp isOpen_ball (isCompact_closedBall z₀ d) hball1
          ((contDiff_rescaledKernel z₀ d).continuous.continuousOn.smul
            (((Complex.continuous_exp.comp hs_cont.neg).sub
              (continuous_const (y := (1 : ℂ)))).continuousOn.mul hH_cont))
          fun z hz ↦ by simp [rescaledKernel_eq_zero_of_not_mem z₀ hd_pos hz]).2
      have hsplit : F z₀ = (∫ z : ℂ, rescaledKernel z₀ d z • H z) +
          ∫ z : ℂ, rescaledKernel z₀ d z • ((Complex.exp (-s z) - 1) * H z) := by
        rw [← hmvp, ← integral_add hint1 hint2]
        congr 1; ext z; simp only [F, ← smul_add]; congr 1; ring
      have hint_ker : Integrable (rescaledKernel z₀ d) volume :=
        ((contDiff_rescaledKernel z₀ d).continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ d)).integrable_of_forall_notMem_eq_zero
          fun z hz ↦ rescaledKernel_eq_zero_of_not_mem z₀ hd_pos hz
      have hI2 : ‖∫ z : ℂ, rescaledKernel z₀ d z • ((Complex.exp (-s z) - 1) * H z)‖ ≤
          (1 / 50) * (K / d ^ 3) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hmono := integral_mono hint2.norm
          (hint_ker.mul_const ((1 / 50) * (K / d ^ 3))) fun z ↦ by
          by_cases hz : z ∈ closedBall z₀ d
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rescaledKernel_nonneg z₀ d z), norm_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hexp_sub z) (hH_bd z hz) (norm_nonneg _) (by norm_num))
              (rescaledKernel_nonneg z₀ d z)
          · simp [rescaledKernel_eq_zero_of_not_mem z₀ hd_pos hz]
        rwa [integral_mul_const, integral_rescaledKernel z₀ hd_pos, one_mul] at hmono
      have hF_bd : ‖F z₀‖ ≤ M₀ / d ^ 3 + (1 / 50) * (K / d ^ 3) :=
        hsplit ▸ (norm_add_le _ _).trans (add_le_add (havg_bd z₀ d hd_pos hd_le1 hball1) hI2)
      have hHz₀_bd : ‖H z₀‖ ≤ (11 / 10) * ‖F z₀‖ := by
        rw [show H z₀ = Complex.exp (s z₀) * F z₀ by
          simp only [F, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul],
          norm_mul]
        exact mul_le_mul_of_nonneg_right (hexp_le z₀) (norm_nonneg _)
      have hK_ineq : K ≤ (44 / 5) * M₀ + (22 / 125) * K := by
        calc K = 8 * d ^ 3 * ‖H z₀‖ := by simp only [K, W, d]; ring
          _ ≤ 8 * d ^ 3 * ((11 / 10) * ‖F z₀‖) := by gcongr
          _ ≤ 8 * d ^ 3 * ((11 / 10) * (M₀ / d ^ 3 + (1 / 50) * (K / d ^ 3))) := by gcongr
          _ = (44 / 5) * M₀ + (22 / 125) * K := by field_simp [hd_pos.ne']; ring
      linarith
    exact fun z hz ↦ (hz₀_max hz).trans hK_le
  intro z hz; rw [mem_ball, dist_zero_right] at hz
  have htend : Tendsto (fun r : ℝ ↦ (r - ‖z‖) ^ 3 * ‖H z‖) (𝓝[<] (1 : ℝ))
      (𝓝 ((1 - ‖z‖) ^ 3 * ‖H z‖)) :=
    ((((continuous_id.sub continuous_const).pow 3).mul
      continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hz] with r ⟨hzr, hr1⟩
  exact hcut r (lt_of_le_of_lt (norm_nonneg z) hzr) hr1 z
    (by rw [mem_closedBall, dist_zero_right]; exact hzr.le)

/-! ### Affine-rescaling helpers -/

private lemma deriv_affine_rescale (h : ℝ → ℝ) (a ρ t : ℝ) :
    deriv (fun r ↦ h (a + ρ * r)) t = ρ * deriv h (a + ρ * t) := by
  have h1 := deriv_comp_mul_left ρ (fun u ↦ h (a + u)) t
  have h2 := deriv_comp_const_add h a (ρ * t)
  rw [h2, smul_eq_mul] at h1; exact h1

private lemma norm_complex_scale {ρ a b : ℝ} (hρ : 0 < ρ) :
    ‖((ρ * a : ℝ) : ℂ) - ((ρ * b : ℝ) : ℂ) * Complex.I‖ =
      ρ * ‖(a : ℂ) - (b : ℂ) * Complex.I‖ := by
  rw [Complex.ofReal_mul, Complex.ofReal_mul,
    show (ρ : ℂ) * (a : ℂ) - (ρ : ℂ) * (b : ℂ) * Complex.I =
      (ρ : ℂ) * ((a : ℂ) - (b : ℂ) * Complex.I) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

private lemma sq_add_sq_triangle {a b c d R : ℝ}
    (h : Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) < R) :
    (a + c) ^ 2 + (b + d) ^ 2 < R ^ 2 := by
  set z₁ : ℂ := (a : ℂ) + (b : ℂ) * Complex.I; set z₂ : ℂ := (c : ℂ) + (d : ℂ) * Complex.I
  have h1 : ‖z₁‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    simp [z₁, Complex.norm_def, Complex.normSq_apply, sq]
  have h2 : ‖z₂‖ = Real.sqrt (c ^ 2 + d ^ 2) := by
    simp [z₂, Complex.norm_def, Complex.normSq_apply, sq]
  have hlt : ‖z₁ + z₂‖ < R := (norm_add_le z₁ z₂).trans_lt (by rwa [h1, h2])
  rw [show (a + c) ^ 2 + (b + d) ^ 2 = ‖z₁ + z₂‖ ^ 2 by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z₁, z₂]; ring]
  nlinarith [norm_nonneg (z₁ + z₂)]

private lemma scaled_drift_le {d M mu1 mu2 : ℝ} (hd : 0 < d)
    (hmu : Real.sqrt (mu1 ^ 2 + mu2 ^ 2) ≤ M) :
    let ρ := (max d⁻¹ (300 * M))⁻¹
    Real.sqrt ((ρ * mu1) ^ 2 + (ρ * mu2) ^ 2) ≤ 1 / 300 := by
  intro ρ
  have hΛ : 0 < max d⁻¹ (300 * M) := lt_of_lt_of_le (inv_pos.mpr hd) (le_max_left _ _)
  have hρ : 0 < ρ := inv_pos.mpr hΛ
  rw [show (ρ * mu1) ^ 2 + (ρ * mu2) ^ 2 = ρ ^ 2 * (mu1 ^ 2 + mu2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
  have h1 := mul_le_mul_of_nonneg_left (le_max_right d⁻¹ (300 * M)) hρ.le
  rw [show ρ * max d⁻¹ (300 * M) = 1 from inv_mul_cancel₀ hΛ.ne'] at h1
  exact (mul_le_mul_of_nonneg_left hmu hρ.le).trans (by linarith)

private lemma scaled_unit_sqrt_lt {ρ a b : ℝ} (hρ : 0 < ρ) (h : a ^ 2 + b ^ 2 < 1) :
    Real.sqrt ((ρ * a) ^ 2 + (ρ * b) ^ 2) < ρ := by
  rw [show (ρ * a) ^ 2 + (ρ * b) ^ 2 = ρ ^ 2 * (a ^ 2 + b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
  have : Real.sqrt (a ^ 2 + b ^ 2) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using h)
  nlinarith

/-! ### Interior and flat oblique boundary gradient bounds -/

private lemma unitDisk_interior_core {mu1 mu2 : ℝ}
    (hmu : Real.sqrt (mu1 ^ 2 + mu2 ^ 2) ≤ 1 / 300) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1})
    (hv_int : IntegrableOn v {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1})
    (hv_pde : ∀ x y : ℝ, x ^ 2 + y ^ 2 < 1 → driftPDE mu1 mu2 v x y) :
    ‖cGrad v (0, 0)‖ ≤ 96 * ∫ p in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}, |v p| := by
  classical
  let D₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
  have hD₁_open : IsOpen D₁ :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  let B₁ : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  have hmaps_B₁ : MapsTo (fun z : ℂ ↦ (z.re, z.im)) (B₁ : Set ℂ) D₁ := fun z hz ↦ by
    change z ∈ ball (0 : ℂ) 1 at hz; rw [mem_ball, dist_zero_right] at hz
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    change z.re ^ 2 + z.im ^ 2 < 1; nlinarith [norm_nonneg z]
  let g : ℂ → ℂ := fun z ↦ cGrad v (z.re, z.im)
  have hfv_c1 : ContDiffOn ℝ 1 (fderiv ℝ v) D₁ :=
    (hv_cd.fderivWithin hD₁_open.uniqueDiffOn (by norm_num)).congr
      fun p hp ↦ (fderivWithin_of_isOpen hD₁_open hp).symm
  have hg_c1 : ContDiffOn ℝ 1 g (B₁ : Set ℂ) := by
    have hcomp := hfv_c1.comp Complex.equivRealProdCLM.contDiff.contDiffOn hmaps_B₁
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hcomp.clm_apply contDiffOn_const)).sub
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hcomp.clm_apply contDiffOn_const)).mul
        contDiffOn_const)
  let lam : ℂ := (mu1 : ℂ) - (mu2 : ℂ) * Complex.I
  have hlam_norm : ‖lam‖ ≤ 1 / 300 := by
    rw [Complex.norm_def, show Complex.normSq lam = mu1 ^ 2 + mu2 ^ 2 by
      simp [lam, Complex.normSq_apply]; ring]; exact hmu
  let gInd : ℂ → ℂ := (B₁ : Set ℂ).indicator g
  let q : ℂ → ℂ := (B₁ : Set ℂ).indicator (vekuaCoeff lam 1 gInd)
  have hq_meas : Measurable q := (measurable_vekuaCoeff lam 1
    (measurable_indicator_of_continuousOn_open B₁.isOpen hg_c1.continuousOn)).indicator
    B₁.isOpen.measurableSet
  have hq_supp : Function.support q ⊆ closedBall (0 : ℂ) 1 := fun z hz ↦
    ball_subset_closedBall (by by_contra h; exact hz (Set.indicator_of_notMem h _))
  have hq_bd : ∀ z : ℂ, ‖q z‖ ≤ 1 / 300 := fun z ↦ by
    by_cases hz : z ∈ (B₁ : Set ℂ)
    · simp only [q, Set.indicator_of_mem hz]
      exact (norm_vekuaCoeff_le norm_one gInd z).trans hlam_norm
    · simp only [q, Set.indicator_of_notMem hz, norm_zero]; norm_num
  have hweak : ∀ ψ : ℂ → ℂ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ (B₁ : Set ℂ) →
      ∫ z : ℂ, (fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I) * g z =
        -2 * ∫ z : ℂ, ψ z * q z * g z := by
    intro ψ hψ_c1 hψ_cpt hψ_sub
    rw [wirtinger_ibp_ball Complex.I hψ_c1 hψ_cpt hψ_sub hg_c1, ← integral_neg,
      ← integral_const_mul]
    congr 1; ext z
    by_cases hz : z ∈ (B₁ : Set ℂ)
    · have hpde_z := complexGrad_wirtinger_of_driftPDE hD₁_open hv_cd (u := 1) norm_one
        (hmaps_B₁ hz) (hv_pde z.re z.im (hmaps_B₁ hz))
      simp only [one_mul, one_pow, mul_one, Complex.re_add_im] at hpde_z
      have hqg := two_mul_vekuaCoeff_mul lam 1 gInd z
      simp only [gInd, Set.indicator_of_mem hz, one_pow, mul_one] at hqg
      rw [hpde_z, show q z = vekuaCoeff lam 1 gInd z from Set.indicator_of_mem hz _, ← hqg]; ring
    · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hψ_sub h))]
  have hF_holo := PaperLib.PDE.bersVekua_holomorphic_of_weakConjWirtingerDeriv B₁ zero_lt_one
    (by norm_num) hq_meas hq_supp hq_bd hg_c1.continuousOn hweak
  set A : ℝ := ∫ p in D₁, |v p|
  have hpre : Complex.measurableEquivRealProd ⁻¹' D₁ = (B₁ : Set ℂ) := by
    ext z; simp only [mem_preimage, Complex.measurableEquivRealProd_apply, D₁, mem_ofPred_eq,
      B₁, TopologicalSpace.Opens.coe_mk, mem_ball, dist_zero_right]
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  obtain ⟨hv_int_C, hv_int_eq⟩ := setIntegral_complex_eq_realProd hpre hv_int.abs
  have havg_bd : ∀ z₀ : ℂ, ∀ d : ℝ, 0 < d → d ≤ 1 → closedBall z₀ d ⊆ ball (0 : ℂ) 1 →
      ‖∫ z : ℂ, rescaledKernel z₀ d z • g z‖ ≤ (8 * A) / d ^ 3 := by
    intro z₀ d hd _ hsub1
    have hnot1 : ∀ z : ℂ, z.im ≤ -1 → z ∉ closedBall z₀ d := fun z hz hm ↦ by
      have hlt : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hsub1 hm
      have h1 : 1 ≤ |z.im| := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith [Complex.abs_im_le_norm z]
    have hibp := ibp_rescaledKernel_halfDisk (-1) (by norm_num) z₀ hd hsub1
      ((hv_cd.of_le (by norm_num)).mono fun p hp ↦ hp.2)
    have hbd0 : ∫ x : ℝ, (rescaledKernel z₀ d ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) : ℂ) *
        (v (x, -1) : ℂ) = 0 := integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.zero_apply]
      rw [rescaledKernel_eq_zero_of_not_mem z₀ hd
        (hnot1 ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) (by simp)), Complex.ofReal_zero, zero_mul])
    have hL : ∫ z : ℂ, rescaledKernel z₀ d z • g z =
        ∫ z in {z : ℂ | -1 < z.im}, (rescaledKernel z₀ d z : ℂ) * cGrad v (z.re, z.im) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [rescaledKernel_eq_zero_of_not_mem z₀ hd (hnot1 z (not_lt.mp hz))]]
      exact congr_arg _ (funext fun z ↦ by simp [g, cGrad, Complex.real_smul])
    have hR : ∫ z in {z : ℂ | -1 < z.im}, ((fderiv ℝ (rescaledKernel z₀ d) z 1 : ℂ) -
          (fderiv ℝ (rescaledKernel z₀ d) z Complex.I : ℂ) * Complex.I) * (v (z.re, z.im) : ℂ) =
        ∫ z in (B₁ : Set ℂ), ((fderiv ℝ (rescaledKernel z₀ d) z 1 : ℂ) -
          (fderiv ℝ (rescaledKernel z₀ d) z Complex.I : ℂ) * Complex.I) * (v (z.re, z.im) : ℂ) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [fderiv_rescaledKernel_eq_zero_of_not_mem z₀ hd (hnot1 z (not_lt.mp hz))],
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (B₁ : Set ℂ)) fun z hz ↦ by
        simp [fderiv_rescaledKernel_eq_zero_of_not_mem z₀ hd (fun h ↦ hz (hsub1 h))]]
    rw [hL, hibp, hbd0, mul_zero, add_zero, norm_neg, hR]
    simpa only [hv_int_eq, A] using integral_rescaledKernel_grad_v_le B₁.isOpen z₀ hd
      (hv_cd.continuousOn.comp Complex.equivRealProdCLM.continuous.continuousOn hmaps_B₁) hv_int_C
  simpa [g] using (weighted_absorption_of_bersVekua hq_meas hq_supp hq_bd hg_c1.continuousOn hF_holo
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)) havg_bd 0
    (mem_ball_self zero_lt_one)).trans_eq (by ring)

/-- Interior disk gradient bound under arbitrary drift: if `v` is `C²` and integrable on the open
disk `D(p₀, R)` and solves `(1/2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0` with `√(μ₁² + μ₂²) ≤ M`, then at
every `p ∈ D(p₀, R)` with `d_p = R - √((p.1 - p₀.1)² + (p.2 - p₀.2)²)` and
`Λ = max d_p⁻¹ (300 M)`, `|∂_x v(p) - i ∂_y v(p)| ≤ 96 Λ³ ∫_{D(p₀, R)} |v|`. -/
theorem disk_interior_gradient_bound {p₀ : ℝ × ℝ} {R mu1 mu2 M : ℝ}
    (hR : 0 < R) (hmu : Real.sqrt (mu1 ^ 2 + mu2 ^ 2) ≤ M) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v {q : ℝ × ℝ | (q.1 - p₀.1) ^ 2 + (q.2 - p₀.2) ^ 2 < R ^ 2})
    (hv_int : IntegrableOn v {q : ℝ × ℝ | (q.1 - p₀.1) ^ 2 + (q.2 - p₀.2) ^ 2 < R ^ 2})
    (hv_pde : ∀ x y : ℝ, (x - p₀.1) ^ 2 + (y - p₀.2) ^ 2 < R ^ 2 →
      (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, y)) s) x +
        deriv (fun s ↦ deriv (fun r ↦ v (x, r)) s) y) -
        mu1 * deriv (fun r ↦ v (r, y)) x + mu2 * deriv (fun r ↦ v (x, r)) y = 0)
    {p : ℝ × ℝ} (hp : (p.1 - p₀.1) ^ 2 + (p.2 - p₀.2) ^ 2 < R ^ 2) :
    ‖((deriv (fun r ↦ v (r, p.2)) p.1 : ℝ) : ℂ) -
        ((deriv (fun r ↦ v (p.1, r)) p.2 : ℝ) : ℂ) * Complex.I‖ ≤
      96 * max (R - Real.sqrt ((p.1 - p₀.1) ^ 2 + (p.2 - p₀.2) ^ 2))⁻¹ (300 * M) ^ 3 *
        ∫ q in {q : ℝ × ℝ | (q.1 - p₀.1) ^ 2 + (q.2 - p₀.2) ^ 2 < R ^ 2}, |v q| := by
  let D : Set (ℝ × ℝ) := {q : ℝ × ℝ | (q.1 - p₀.1) ^ 2 + (q.2 - p₀.2) ^ 2 < R ^ 2}
  let D₁ : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}
  have hD_open : IsOpen D := isOpen_lt (((continuous_fst.sub continuous_const).pow 2).add
    ((continuous_snd.sub continuous_const).pow 2)) continuous_const
  have hD₁_open : IsOpen D₁ :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  set d : ℝ := R - Real.sqrt ((p.1 - p₀.1) ^ 2 + (p.2 - p₀.2) ^ 2)
  have hd_pos : 0 < d := by linarith [(Real.sqrt_lt' hR).mpr hp]
  set Λ : ℝ := max d⁻¹ (300 * M)
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (inv_pos.mpr hd_pos) (le_max_left _ _)
  set ρ : ℝ := Λ⁻¹; have hρ_pos : 0 < ρ := inv_pos.mpr hΛ_pos
  have hρ_le_d : ρ ≤ d := by
    simpa [ρ, inv_inv] using inv_anti₀ (inv_pos.mpr hd_pos) (le_max_left d⁻¹ (300 * M))
  let T : ℝ × ℝ → ℝ × ℝ := fun ξ ↦ p + ρ • ξ; let w : ℝ × ℝ → ℝ := fun ξ ↦ v (T ξ)
  have hT_coord : ∀ ξ : ℝ × ℝ, T ξ = (p.1 + ρ * ξ.1, p.2 + ρ * ξ.2) := fun ξ ↦ by ext <;> simp [T]
  have hmaps : MapsTo T D₁ D := fun ξ (hξ : ξ.1 ^ 2 + ξ.2 ^ 2 < 1) ↦ by
    change (p.1 + ρ * ξ.1 - p₀.1) ^ 2 + (p.2 + ρ * ξ.2 - p₀.2) ^ 2 < R ^ 2
    rw [show p.1 + ρ * ξ.1 - p₀.1 = (p.1 - p₀.1) + ρ * ξ.1 by ring,
      show p.2 + ρ * ξ.2 - p₀.2 = (p.2 - p₀.2) + ρ * ξ.2 by ring]
    exact sq_add_sq_triangle (by linarith [scaled_unit_sqrt_lt hρ_pos hξ])
  have hw_cd : ContDiffOn ℝ 2 w D₁ :=
    hv_cd.comp (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn hmaps
  obtain ⟨hw_int, hw_int_le⟩ :=
    integrableOn_affine_rescale hD₁_open.measurableSet hD_open.measurableSet hv_int p hρ_pos hmaps
  rw [Module.finrank_prod, Module.finrank_self] at hw_int_le
  have hw_pde : ∀ ξ η : ℝ, ξ ^ 2 + η ^ 2 < 1 → driftPDE (ρ * mu1) (ρ * mu2) w ξ η := by
    intro ξ η hsq; have hq := hmaps (x := (ξ, η)) hsq; rw [hT_coord] at hq
    rw [show w = fun q : ℝ × ℝ ↦ v (p.1 + ρ * q.1, p.2 + ρ * q.2) by ext q; simp [w, hT_coord]]
    exact affine_rescale_driftPDE (hv_pde _ _ hq)
  have hcore := unitDisk_interior_core (scaled_drift_le hd_pos hmu) hw_cd hw_int hw_pde
  have hv_at : DifferentiableAt ℝ v p :=
    (hv_cd.contDiffAt (hD_open.mem_nhds hp)).differentiableAt (by norm_num)
  have hw_fd : fderiv ℝ w ((0 : ℝ), (0 : ℝ)) = ρ • fderiv ℝ v p := by
    have hT0 : T ((0 : ℝ), (0 : ℝ)) = p := by simp [T]
    have hT_fd : HasFDerivAt T (ρ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) ((0 : ℝ), (0 : ℝ)) :=
      ((hasFDerivAt_id ((0 : ℝ), (0 : ℝ))).const_smul ρ).const_add p
    have hcomp := ((hT0 ▸ hv_at.hasFDerivAt).comp ((0 : ℝ), (0 : ℝ)) hT_fd).fderiv
    change fderiv ℝ w ((0 : ℝ), (0 : ℝ)) = _ at hcomp
    rw [hcomp]; exact ContinuousLinearMap.ext fun q ↦ by simp [hT0]
  have hdx : deriv (fun r ↦ v (r, p.2)) p.1 = fderiv ℝ v p (1, 0) :=
    (hv_at.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hdy : deriv (fun r ↦ v (p.1, r)) p.2 = fderiv ℝ v p (0, 1) :=
    (hv_at.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  rw [cGrad, hw_fd] at hcore; simp only [smul_apply, smul_eq_mul] at hcore
  rw [norm_complex_scale hρ_pos, ← hdx, ← hdy] at hcore
  rw [← mul_le_mul_iff_right₀ hρ_pos]
  calc ρ * ‖((deriv (fun r ↦ v (r, p.2)) p.1 : ℝ) : ℂ) -
          ((deriv (fun r ↦ v (p.1, r)) p.2 : ℝ) : ℂ) * Complex.I‖
    ≤ 96 * ∫ q in D₁, |w q| := hcore
    _ ≤ 96 * ((ρ ^ 2)⁻¹ * ∫ q in D, |v q|) := mul_le_mul_of_nonneg_left hw_int_le (by norm_num)
    _ = ρ * (96 * Λ ^ 3 * ∫ q in D, |v q|) := by simp only [ρ]; field_simp [hΛ_pos.ne']

/-- Unit-disk interior gradient bound under small drift (corollary of
`disk_interior_gradient_bound`): if `v` is `C²` and integrable on the open unit disk and solves
`(1/2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0` with `√(μ₁² + μ₂²) ≤ 1/300`, then
`|∂_x v(0, 0) - i ∂_y v(0, 0)| ≤ 1300 ∫_{D₁} |v|`. -/
theorem unitDisk_interior_gradient_bound {mu1 mu2 : ℝ}
    (hmu : Real.sqrt (mu1 ^ 2 + mu2 ^ 2) ≤ 1 / 300) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1})
    (hv_int : IntegrableOn v {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1})
    (hv_pde : ∀ x y : ℝ, x ^ 2 + y ^ 2 < 1 →
      (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, y)) s) x +
        deriv (fun s ↦ deriv (fun r ↦ v (x, r)) s) y) -
        mu1 * deriv (fun r ↦ v (r, y)) x + mu2 * deriv (fun r ↦ v (x, r)) y = 0) :
    ‖((deriv (fun r ↦ v (r, 0)) 0 : ℝ) : ℂ) -
        ((deriv (fun r ↦ v (0, r)) 0 : ℝ) : ℂ) * Complex.I‖ ≤
      1300 * ∫ p in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}, |v p| := by
  have h := disk_interior_gradient_bound (p₀ := (0, 0)) (R := 1) (M := 1 / 300)
    zero_lt_one hmu (by simpa using hv_cd) (by simpa using hv_int)
    (fun x y hxy ↦ hv_pde x y (by simpa using hxy)) (p := (0, 0)) (by norm_num)
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_zero, inv_one, one_pow] at h
  norm_num at h
  linarith [show (0 : ℝ) ≤ ∫ p in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}, |v p| from
    integral_nonneg fun _ ↦ abs_nonneg _]

private lemma volume_im_eq_zero : volume {z : ℂ | z.im = 0} = 0 := by
  have hpre : {z : ℂ | z.im = 0} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {(0 : ℝ)}) := by
    ext z; simp [Complex.measurableEquivRealProd_apply]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma unitHalfDisk_oblique_core {r0 mu1 mu2 : ℝ}
    (hmu : Real.sqrt (mu1 ^ 2 + mu2 ^ 2) ≤ 1 / 300) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1})
    (hv_int : IntegrableOn v {p : ℝ × ℝ | 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1})
    (hv_bdry : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo (-1) 1))
    (hv_pde : ∀ x y : ℝ, 0 < y → x ^ 2 + y ^ 2 < 1 → driftPDE mu1 mu2 v x y)
    (hv_bc : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      derivWithin (fun r ↦ v (x, r)) (Set.Ici 0) 0 - r0 * deriv (fun r ↦ v (r, 0)) x = 0) :
    ∀ p : ℝ × ℝ, 0 ≤ p.2 → p.1 ^ 2 + p.2 ^ 2 < 1 →
      (1 - Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 3 *
        ‖((fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1} p (1, 0) : ℝ) : ℂ) -
            ((fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1} p (0, 1) : ℝ) : ℂ) *
              Complex.I‖ ≤
        192 * (∫ q in {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1}, |v q|) +
          24 * (∫ x in Set.Ioo (-1 : ℝ) 1, |v (x, 0)|) := by
  classical
  let Dpos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
  let Dpp : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
  have hDpp_open : IsOpen Dpp :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have hDpp_sub : Dpp ⊆ Dpos := fun p hp ↦ ⟨le_of_lt hp.1, hp.2⟩
  let B₁ : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  let u : ℂ := Complex.exp ((Real.arctan r0 : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.arctan r0)
  let gpos : ℂ → ℂ := fun z ↦
    ((fderivWithin ℝ v Dpos (z.re, z.im) (1, 0) : ℝ) : ℂ) -
      ((fderivWithin ℝ v Dpos (z.re, z.im) (0, 1) : ℝ) : ℂ) * Complex.I
  let H : ℂ → ℂ := fun z ↦
    if 0 ≤ z.im then u * gpos z else starRingEnd ℂ (u * gpos (starRingEnd ℂ z))
  have hmaps_pos : MapsTo (fun z : ℂ ↦ (z.re, z.im)) ((B₁ : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) Dpos :=
    fun z ⟨hzb, hzi⟩ ↦ by
      change z ∈ ball (0 : ℂ) 1 at hzb; rw [mem_ball, dist_zero_right] at hzb
      have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      exact ⟨show (0 : ℝ) ≤ z.im from hzi, by
        change z.re ^ 2 + z.im ^ 2 < 1; nlinarith [norm_nonneg z]⟩
  have hfv_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ v Dpos) Dpos :=
    hv_cd.fderivWithin uniqueDiffOn_halfDisk (by norm_num)
  have hgpos_c1 : ContDiffOn ℝ 1 gpos ((B₁ : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) := by
    have hcomp := hfv_c1.comp Complex.equivRealProdCLM.contDiff.contDiffOn hmaps_pos
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hcomp.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ)))))).sub
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hcomp.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ)))))).mul
        contDiffOn_const)
  have hH_c1_pos : ContDiffOn ℝ 1 H ((B₁ : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) :=
    ((contDiffOn_const (c := u)).mul hgpos_c1).congr fun z hz ↦ by
      simp only [H, show (0 : ℝ) ≤ z.im from hz.2, ↓reduceIte]
  have hbc_real : ∀ x ∈ Ioo (-1 : ℝ) 1,
      starRingEnd ℂ (u * gpos (x : ℂ)) = u * gpos (x : ℂ) := by
    intro x ⟨hx1, hx2⟩
    have hv_fd :=
      (hv_cd.differentiableOn (by norm_num) (x, 0) ⟨le_rfl, by nlinarith⟩).hasFDerivWithinAt
    have hdx : deriv (fun r ↦ v (r, 0)) x = fderivWithin ℝ v Dpos (x, 0) (1, 0) :=
      ((hv_fd.comp_hasDerivWithinAt x (((hasDerivAt_id x).prodMk
        (hasDerivAt_const x (0 : ℝ))).hasDerivWithinAt)
        (fun r (hr : r ∈ Ioo (-1 : ℝ) 1) ↦ ⟨le_rfl, by
          change r ^ 2 + (0 : ℝ) ^ 2 < 1
          have hr1 : -1 < r := hr.1; have hr2 : r < 1 := hr.2; nlinarith⟩)
        ).hasDerivAt (isOpen_Ioo.mem_nhds ⟨hx1, hx2⟩)).deriv
    have hdy : derivWithin (fun r ↦ v (x, r)) (Ici 0) 0 = fderivWithin ℝ v Dpos (x, 0) (0, 1) := by
      set δ : ℝ := Real.sqrt (1 - x ^ 2)
      have hδ : 0 < δ := Real.sqrt_pos.mpr (by nlinarith)
      have hd1 := hv_fd.comp_hasDerivWithinAt 0
        (((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))).hasDerivWithinAt)
        (fun r (hr : r ∈ Ico 0 δ) ↦ ⟨hr.1, by
          have hsq : r ^ 2 < δ ^ 2 := by nlinarith [hr.1, hr.2]
          rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - x ^ 2)] at hsq; linarith⟩)
      exact (hd1.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, hδ,
        fun r hr ↦ ⟨hr.2, hr.1⟩⟩)).derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)
    have hbc_x : fderivWithin ℝ v Dpos (x, 0) (0, 1) =
        r0 * fderivWithin ℝ v Dpos (x, 0) (1, 0) := by
      have hbc0 := hv_bc x ⟨hx1, hx2⟩; rw [hdx, hdy] at hbc0; linarith
    have hpos : 0 < Real.sqrt (1 + r0 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsqC : (Real.sqrt (1 + r0 ^ 2) : ℂ) ^ 2 = 1 + (r0 : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + r0 ^ 2)
    have hprod : u * gpos (x : ℂ) =
        ((Real.sqrt (1 + r0 ^ 2) * fderivWithin ℝ v Dpos (x, 0) (1, 0) : ℝ) : ℂ) := by
      simp only [u, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_arctan, Real.sin_arctan, gpos, Complex.ofReal_re, Complex.ofReal_im, hbc_x]
      push_cast; field_simp [hpos.ne']
      linear_combination -(fderivWithin ℝ v Dpos (x, 0) (1, 0) : ℂ) * hsqC -
        (r0 : ℂ) ^ 2 * (fderivWithin ℝ v Dpos (x, 0) (1, 0) : ℂ) * Complex.I_sq
    rw [hprod, Complex.conj_ofReal]
  have hH_conj : ∀ z ∈ (B₁ : Set ℂ), H (starRingEnd ℂ z) = starRingEnd ℂ (H z) := fun z hz ↦ by
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · simp only [H, not_le.mpr hlt, show 0 ≤ (starRingEnd ℂ z).im by simp [hlt.le],
        ↓reduceIte, starRingEnd_self_apply]
    · have hcz : starRingEnd ℂ z = z := Complex.conj_eq_iff_im.mpr heq
      have hre : z.re ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt
        (by simpa [B₁, mem_ball, dist_zero_right] using hz))
      have hz_r : z = (z.re : ℂ) := by apply Complex.ext <;> simp [heq]
      rw [hcz, hz_r]; simp only [H, Complex.ofReal_im, le_refl, ↓reduceIte]
      exact (hbc_real z.re hre).symm
    · simp only [H, hgt.le, show ¬ (0 ≤ (starRingEnd ℂ z).im) by simp [hgt],
        ↓reduceIte, starRingEnd_self_apply]
  have hH_cont : ContinuousOn H (B₁ : Set ℂ) := by
    have hneg_cont : ContinuousOn H ((B₁ : Set ℂ) ∩ {z : ℂ | z.im ≤ 0}) :=
      (Complex.conjCLE.continuous.comp_continuousOn
        (hH_c1_pos.continuousOn.comp Complex.conjCLE.continuous.continuousOn fun z hz ↦
          ⟨by simpa [B₁, mem_ball, dist_zero_right] using hz.1, by simpa using hz.2⟩)).congr
        fun z hz ↦ by simp only [Function.comp_def, Complex.conjCLE_apply]; rw [hH_conj z hz.1,
          starRingEnd_self_apply]
    intro z hz
    rcases lt_trichotomy z.im 0 with hlt | h0 | hgt
    · exact ((hneg_cont z ⟨hz, hlt.le⟩).continuousAt (Filter.mem_of_superset
        ((B₁.isOpen.inter (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨hz, hlt⟩)
        fun w hw ↦ ⟨hw.1, hw.2.le⟩)).continuousWithinAt
    · have h1 := (hH_c1_pos.continuousOn z ⟨hz, h0.ge⟩).mono_of_mem_nhdsWithin (by
        simpa [inter_comm] using inter_mem_nhdsWithin {w : ℂ | 0 ≤ w.im} (B₁.isOpen.mem_nhds hz))
      have h2 := (hneg_cont z ⟨hz, h0.le⟩).mono_of_mem_nhdsWithin (by
        simpa [inter_comm] using inter_mem_nhdsWithin {w : ℂ | w.im ≤ 0} (B₁.isOpen.mem_nhds hz))
      have hloc := h1.union h2
      rw [show ({w : ℂ | 0 ≤ w.im} ∪ {w : ℂ | w.im ≤ 0}) = univ by ext w; simp [le_total],
        continuousWithinAt_univ] at hloc
      exact hloc.continuousWithinAt
    · exact ((hH_c1_pos.continuousOn z ⟨hz, hgt.le⟩).continuousAt (Filter.mem_of_superset
        ((B₁.isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds ⟨hz, hgt⟩)
        fun w hw ↦ ⟨hw.1, hw.2.le⟩)).continuousWithinAt
  let lam : ℂ := (mu1 : ℂ) - (mu2 : ℂ) * Complex.I
  have hlam_norm : ‖lam‖ ≤ 1 / 300 := by
    rw [Complex.norm_def, show Complex.normSq lam = mu1 ^ 2 + mu2 ^ 2 by
      simp [lam, Complex.normSq_apply]; ring]; exact hmu
  let HInd : ℂ → ℂ := (B₁ : Set ℂ).indicator H
  let qpos : ℂ → ℂ := vekuaCoeff lam u HInd
  let q : ℂ → ℂ := fun z ↦
    if z ∈ (B₁ : Set ℂ) then
      if 0 < z.im then qpos z else if z.im < 0 then starRingEnd ℂ (qpos (starRingEnd ℂ z)) else 0
    else 0
  have hqpos_meas : Measurable qpos :=
    measurable_vekuaCoeff lam u (measurable_indicator_of_continuousOn_open B₁.isOpen hH_cont)
  have hq_meas : Measurable q :=
    Measurable.ite B₁.isOpen.measurableSet
      (Measurable.ite (isOpen_lt continuous_const Complex.continuous_im).measurableSet hqpos_meas
        (Measurable.ite (isOpen_lt Complex.continuous_im continuous_const).measurableSet
          (Complex.conjCLE.continuous.measurable.comp
            (hqpos_meas.comp Complex.conjCLE.continuous.measurable)) measurable_const))
      measurable_const
  have hq_supp : Function.support q ⊆ closedBall (0 : ℂ) 1 := fun z hz ↦ by
    have hzB : z ∈ (B₁ : Set ℂ) := by by_contra h; exact hz (by simp only [q, h, ↓reduceIte])
    exact ball_subset_closedBall hzB
  have hq_bd : ∀ z : ℂ, ‖q z‖ ≤ 1 / 300 := fun z ↦ by
    have hqb := fun w ↦ (norm_vekuaCoeff_le hu_norm HInd w).trans hlam_norm
    by_cases hz : z ∈ (B₁ : Set ℂ)
    · by_cases hp : 0 < z.im
      · simp only [q, hz, hp, ↓reduceIte]; exact hqb z
      · by_cases hn : z.im < 0
        · simp only [q, hz, hp, hn, ↓reduceIte, Complex.norm_conj]; exact hqb _
        · simp only [q, hz, hp, hn, ↓reduceIte, norm_zero]; norm_num
    · simp only [q, hz, ↓reduceIte, norm_zero]; norm_num
  have hq_conj : ∀ z ∈ (B₁ : Set ℂ), q (starRingEnd ℂ z) = starRingEnd ℂ (q z) := fun z hz ↦ by
    have hcz : starRingEnd ℂ z ∈ (B₁ : Set ℂ) := by simpa [B₁, mem_ball, dist_zero_right] using hz
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · simp only [q, hz, hcz, hlt, not_lt.mpr hlt.le, show 0 < (starRingEnd ℂ z).im by simp [hlt],
        ↓reduceIte, starRingEnd_self_apply]
    · simp only [q, hz, hcz, heq, lt_irrefl, Complex.conj_im, neg_zero, ↓reduceIte, map_zero]
    · simp only [q, hz, hcz, hgt, show ¬ (0 < (starRingEnd ℂ z).im) by simp [hgt.le],
        show (starRingEnd ℂ z).im < 0 by simp [hgt], ↓reduceIte, starRingEnd_self_apply]
  have hPDE_pos : ∀ z ∈ (B₁ : Set ℂ), 0 < z.im →
      fderiv ℝ H z 1 + Complex.I * fderiv ℝ H z Complex.I = 2 * q z * H z := fun z hz hzim ↦ by
    have hz_pp : (z.re, z.im) ∈ Dpp := ⟨hzim, (hmaps_pos ⟨hz, hzim.le⟩).2⟩
    have hloc : H =ᶠ[𝓝 z] fun w : ℂ ↦ u * cGrad v (w.re, w.im) := by
      filter_upwards [(B₁.isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
        ⟨hz, hzim⟩] with w ⟨hwb, hwi⟩
      have hfd_eq : fderivWithin ℝ v Dpos (w.re, w.im) = fderiv ℝ v (w.re, w.im) :=
        fderivWithin_of_mem_nhds
          (Filter.mem_of_superset (hDpp_open.mem_nhds ⟨hwi, (hmaps_pos ⟨hwb, hwi.le⟩).2⟩) hDpp_sub)
      simp only [H, gpos, cGrad, show (0 : ℝ) ≤ w.im from le_of_lt hwi, ↓reduceIte, hfd_eq]
    have hwirt := complexGrad_wirtinger_of_driftPDE hDpp_open (hv_cd.mono hDpp_sub) hu_norm hz_pp
      (hv_pde z.re z.im hz_pp.1 hz_pp.2)
    rw [Complex.re_add_im] at hwirt
    have htv := two_mul_vekuaCoeff_mul lam u HInd z
    simp only [HInd, Set.indicator_of_mem hz] at htv
    rw [hloc.fderiv_eq, hwirt, ← hloc.eq_of_nhds,
      show q z = vekuaCoeff lam u HInd z by simp only [q, qpos, hz, hzim, ↓reduceIte]]
    exact htv.symm
  have hweak := PaperLib.PDE.weakVekua_of_conjSymmetric_contDiffOn_halfPlane B₁
    (fun z ↦ by simp [B₁, mem_ball, dist_zero_right]) hH_cont hH_conj hH_c1_pos hq_conj hPDE_pos
  have hF_holo := PaperLib.PDE.bersVekua_holomorphic_of_weakConjWirtingerDeriv B₁ zero_lt_one
    (by norm_num) hq_meas hq_supp hq_bd hH_cont hweak
  set A : ℝ := ∫ q in Dpp, |v q|; set B : ℝ := ∫ x in Ioo (-1 : ℝ) 1, |v (x, 0)|
  have hpre_pp : Complex.measurableEquivRealProd ⁻¹' Dpp = {z : ℂ | 0 < z.im} ∩ (B₁ : Set ℂ) := by
    ext z; simp only [mem_preimage, Complex.measurableEquivRealProd_apply, Dpp, mem_inter_iff,
      mem_ofPred_eq, B₁, TopologicalSpace.Opens.coe_mk, mem_ball, dist_zero_right]
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by nlinarith [norm_nonneg z]⟩
  obtain ⟨hv_int_C, hv_int_eq⟩ := setIntegral_complex_eq_realProd hpre_pp hv_int.abs
  have hopen_im : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hupper_bd : ∀ w₀ : ℂ, ∀ d : ℝ, 0 < d → d ≤ 1 → closedBall w₀ d ⊆ ball (0 : ℂ) 1 →
      ‖∫ z in {z : ℂ | 0 < z.im}, rescaledKernel w₀ d z • H z‖ ≤ (8 * A + B) / d ^ 3 := by
    intro w₀ d hd hd_le hsub1
    have hibp := ibp_rescaledKernel_halfDisk 0 zero_le_one w₀ hd hsub1 (hv_cd.of_le (by norm_num))
    have heq_u : ∫ z in {z : ℂ | 0 < z.im}, rescaledKernel w₀ d z • H z =
        u * ∫ z in {z : ℂ | 0 < z.im}, (rescaledKernel w₀ d z : ℂ) * cGrad v (z.re, z.im) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hopen_im.measurableSet fun z (hz : 0 < z.im) ↦ ?_
      by_cases hzb : z ∈ (B₁ : Set ℂ)
      · have hfd : fderivWithin ℝ v Dpos (z.re, z.im) = fderiv ℝ v (z.re, z.im) :=
          fderivWithin_of_mem_nhds (Filter.mem_of_superset
            (hDpp_open.mem_nhds ⟨hz, (hmaps_pos ⟨hzb, le_of_lt hz⟩).2⟩) hDpp_sub)
        simp only [H, le_of_lt hz, ↓reduceIte, Complex.real_smul, gpos, cGrad, hfd]; ring
      · simp [rescaledKernel_eq_zero_of_not_mem w₀ hd (fun hm ↦ hzb (hsub1 hm))]
    have hbd_eq : ∫ x : ℝ, (rescaledKernel w₀ d ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) : ℂ) *
          (v (x, 0) : ℂ) =
        ∫ x in Ioo (-1 : ℝ) 1, (rescaledKernel w₀ d (x : ℂ) : ℂ) * (v (x, 0) : ℂ) := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hn : (x : ℂ) ∉ closedBall w₀ d := fun hm ↦ hx (by
          have hlt : ‖(x : ℂ)‖ < 1 := by simpa [mem_ball, dist_zero_right] using hsub1 hm
          rw [Complex.norm_real, Real.norm_eq_abs] at hlt; exact abs_lt.mp hlt)
        simp [rescaledKernel_eq_zero_of_not_mem w₀ hd hn]).symm
    rw [heq_u, norm_mul, hu_norm, one_mul, hibp, hbd_eq]
    have heq1 := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
      (s := {z : ℂ | 0 < z.im} ∩ (B₁ : Set ℂ)) (t := {z : ℂ | 0 < z.im})
      (f := fun z : ℂ ↦ ((fderiv ℝ (rescaledKernel w₀ d) z 1 : ℂ) -
        (fderiv ℝ (rescaledKernel w₀ d) z Complex.I : ℂ) * Complex.I) * (v (z.re, z.im) : ℂ))
      hopen_im.measurableSet.nullMeasurableSet inter_subset_left
      (Filter.Eventually.of_forall fun z hz ↦ by
        simp [fderiv_rescaledKernel_eq_zero_of_not_mem w₀ hd (fun h ↦ hz.2 ⟨hz.1, hsub1 h⟩)])
    have hterm1 : ‖-(∫ z in {z : ℂ | 0 < z.im},
        ((fderiv ℝ (rescaledKernel w₀ d) z 1 : ℂ) -
          (fderiv ℝ (rescaledKernel w₀ d) z Complex.I : ℂ) * Complex.I) * (v (z.re, z.im) : ℂ))‖ ≤
        (8 * A) / d ^ 3 := by
      rw [norm_neg, heq1]
      simpa only [hv_int_eq, A] using integral_rescaledKernel_grad_v_le (hopen_im.inter B₁.isOpen)
        w₀ hd (hv_cd.continuousOn.comp
          (Complex.continuous_re.prodMk Complex.continuous_im).continuousOn
          fun z hz ↦ hmaps_pos ⟨hz.2, show (0 : ℝ) ≤ z.im from le_of_lt hz.1⟩) hv_int_C
    have hd23 : (d ^ 2)⁻¹ ≤ (d ^ 3)⁻¹ := inv_anti₀ (pow_pos hd 3) (by nlinarith)
    have hpt2 : ∀ x : ℝ, ‖(rescaledKernel w₀ d (x : ℂ) : ℂ) * (v (x, 0) : ℂ)‖ ≤
        (d ^ 3)⁻¹ * |v (x, 0)| := fun x ↦ by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (rescaledKernel_nonneg w₀ d _)]
      exact mul_le_mul_of_nonneg_right ((rescaledKernel_le w₀ d _).trans hd23) (abs_nonneg _)
    have hterm2 : ‖Complex.I * ∫ x in Ioo (-1 : ℝ) 1,
        (rescaledKernel w₀ d (x : ℂ) : ℂ) * (v (x, 0) : ℂ)‖ ≤ B / d ^ 3 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hfm : AEStronglyMeasurable
          (fun x : ℝ ↦ ‖(rescaledKernel w₀ d (x : ℂ) : ℂ) * (v (x, 0) : ℂ)‖)
          (volume.restrict (Ioo (-1 : ℝ) 1)) := by
        rw [show (fun x : ℝ ↦ ‖(rescaledKernel w₀ d (x : ℂ) : ℂ) * (v (x, 0) : ℂ)‖) =
            fun x : ℝ ↦ ‖(rescaledKernel w₀ d (x : ℂ) : ℂ)‖ * |v (x, 0)| by
          ext x; rw [norm_mul, show ‖(v (x, 0) : ℂ)‖ = |v (x, 0)| by simp]]
        exact ((Complex.continuous_ofReal.comp
          ((contDiff_rescaledKernel w₀ d).continuous.comp Complex.continuous_ofReal)).norm
          |>.aestronglyMeasurable).mul hv_bdry.abs.aestronglyMeasurable
      have hint2 := (hv_bdry.abs.const_mul (d ^ 3)⁻¹).mono' hfm (Filter.Eventually.of_forall fun x ↦
        by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt2 x)
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono hint2 (hv_bdry.abs.const_mul _) hpt2).trans_eq
          (by rw [integral_const_mul, div_eq_inv_mul]))
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have havg_bd : ∀ z₀ : ℂ, ∀ d : ℝ, 0 < d → d ≤ 1 → closedBall z₀ d ⊆ ball (0 : ℂ) 1 →
      ‖∫ z : ℂ, rescaledKernel z₀ d z • H z‖ ≤ (16 * A + 2 * B) / d ^ 3 := by
    intro z₀ d hd hd_le hsub1
    have hint_H : Integrable (fun z : ℂ ↦ rescaledKernel z₀ d z • H z) volume :=
      (continuous_integrable_of_supp B₁.isOpen (isCompact_closedBall z₀ d) hsub1
        ((contDiff_rescaledKernel z₀ d).continuous.continuousOn.smul hH_cont)
        fun z hz ↦ by simp [rescaledKernel_eq_zero_of_not_mem z₀ hd hz]).2
    have hsplit : ∫ z : ℂ, rescaledKernel z₀ d z • H z =
        (∫ z in {z : ℂ | 0 < z.im}, rescaledKernel z₀ d z • H z) +
          ∫ z in {z : ℂ | z.im < 0}, rescaledKernel z₀ d z • H z := by
      have hae : ({z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im < 0}) =ᵐ[volume] (univ : Set ℂ) :=
        ae_iff.mpr (measure_mono_null (fun z hz ↦ by
          by_contra hne; exact hz (by simpa using lt_or_gt_of_ne (Ne.symm hne))) volume_im_eq_zero)
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        setIntegral_union (Set.disjoint_left.mpr fun z (h1 : 0 < z.im) (h2 : z.im < 0) ↦
          lt_asymm h1 h2) (isOpen_lt Complex.continuous_im continuous_const).measurableSet
          hint_H.integrableOn hint_H.integrableOn]
    have hlower : ‖∫ z in {z : ℂ | z.im < 0}, rescaledKernel z₀ d z • H z‖ ≤
        (8 * A + B) / d ^ 3 := by
      have hchg := Complex.conjLIE.measurePreserving.setIntegral_preimage_emb
        Complex.conjLIE.toHomeomorph.measurableEmbedding
        (fun z : ℂ ↦ rescaledKernel z₀ d z • H z) {z : ℂ | z.im < 0}
      rw [show Complex.conjLIE ⁻¹' {z : ℂ | z.im < 0} = {z : ℂ | 0 < z.im} by ext z; simp] at hchg
      have hsub1_c : closedBall (starRingEnd ℂ z₀) d ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm] at hz
        have hcz : starRingEnd ℂ z ∈ closedBall z₀ d := by
          rw [mem_closedBall, dist_eq_norm,
            show starRingEnd ℂ z - z₀ = starRingEnd ℂ (z - starRingEnd ℂ z₀) by simp,
            Complex.norm_conj]; exact hz
        simpa [mem_ball, dist_zero_right] using hsub1 hcz
      have hint_c : IntegrableOn (fun z : ℂ ↦ rescaledKernel (starRingEnd ℂ z₀) d z • H z)
          {z : ℂ | 0 < z.im} volume :=
        (continuous_integrable_of_supp B₁.isOpen (isCompact_closedBall (starRingEnd ℂ z₀) d) hsub1_c
          ((contDiff_rescaledKernel _ d).continuous.continuousOn.smul hH_cont)
          fun z hz ↦ by simp [rescaledKernel_eq_zero_of_not_mem _ hd hz]).2.integrableOn
      have hcongr : ∫ z in {z : ℂ | 0 < z.im},
            rescaledKernel z₀ d (Complex.conjLIE z) • H (Complex.conjLIE z) =
          starRingEnd ℂ (∫ z in {z : ℂ | 0 < z.im},
            rescaledKernel (starRingEnd ℂ z₀) d z • H z) := by
        have hcomm := ContinuousLinearMap.integral_comp_comm
          Complex.conjCLE.toContinuousLinearMap hint_c
        change ∫ z in {z : ℂ | 0 < z.im},
            starRingEnd ℂ (rescaledKernel (starRingEnd ℂ z₀) d z • H z) =
          starRingEnd ℂ (∫ z in {z : ℂ | 0 < z.im},
            rescaledKernel (starRingEnd ℂ z₀) d z • H z) at hcomm
        rw [← hcomm]; refine setIntegral_congr_fun hopen_im.measurableSet fun z _ ↦ ?_
        have hker_c : rescaledKernel z₀ d (starRingEnd ℂ z) =
            rescaledKernel (starRingEnd ℂ z₀) d z := by
          unfold rescaledKernel polyRadialKernel
          rw [show (starRingEnd ℂ z - z₀) / (d : ℂ) =
              starRingEnd ℂ ((z - starRingEnd ℂ z₀) / (d : ℂ)) by simp [map_div₀, map_sub],
            Complex.norm_conj]
        change rescaledKernel z₀ d (starRingEnd ℂ z) • H (starRingEnd ℂ z) =
          starRingEnd ℂ (rescaledKernel (starRingEnd ℂ z₀) d z • H z)
        rw [hker_c, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
        by_cases hz1 : z ∈ (B₁ : Set ℂ)
        · rw [hH_conj z hz1]
        · simp [rescaledKernel_eq_zero_of_not_mem _ hd (fun h ↦ hz1 (hsub1_c h))]
      rw [← hchg, hcongr, Complex.norm_conj]; exact hupper_bd (starRingEnd ℂ z₀) d hd hd_le hsub1_c
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add (hupper_bd z₀ d hd hd_le hsub1) hlower).trans_eq
      (by ring))
  have hw := weighted_absorption_of_bersVekua hq_meas hq_supp hq_bd hH_cont hF_holo
    (by positivity) havg_bd
  intro p hp2 hp1; set z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hz_norm : ‖z‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  have hHz_eq : ‖H z‖ = ‖((fderivWithin ℝ v Dpos p (1, 0) : ℝ) : ℂ) -
      ((fderivWithin ℝ v Dpos p (0, 1) : ℝ) : ℂ) * Complex.I‖ := by
    simp only [H, show z.im = p.2 by simp [z], hp2, ↓reduceIte, norm_mul, hu_norm, one_mul, gpos,
      show z.re = p.1 by simp [z]]
  have h := hw z (by
    rw [mem_ball, dist_zero_right, hz_norm]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hp1))
  rw [hz_norm, hHz_eq] at h; exact h.trans_eq (by ring)

/-- Half-disk flat oblique boundary gradient bound under arbitrary drift: if `v` is `C²` on
`D⁺(x₀, R)`, integrable on `D⁺⁺(x₀, R)` and on `(x₀ - R, x₀ + R) × {0}`, solves
`(1/2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0` with `√(μ₁² + μ₂²) ≤ M`, and obeys
`∂_y^+ v(x, 0) - r₀ ∂_x v(x, 0) = 0`, then at every `p ∈ D⁺(x₀, R)` with
`d_p = R - √((p.1 - x₀)² + p.2²)` and `Λ = max d_p⁻¹ (300 M)`,
`|∂_x^+ v(p) - i ∂_y^+ v(p)| ≤ 1536 Λ³ ∫_{D⁺⁺} |v| + 192 Λ² ∫_{x₀ - R}^{x₀ + R} |v(s, 0)|`. -/
theorem halfDisk_oblique_gradient_bound {x₀ R r0 mu1 mu2 M : ℝ}
    (hR : 0 < R) (hmu : Real.sqrt (mu1 ^ 2 + mu2 ^ 2) ≤ M) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v {q : ℝ × ℝ | 0 ≤ q.2 ∧ (q.1 - x₀) ^ 2 + q.2 ^ 2 < R ^ 2})
    (hv_int : IntegrableOn v {q : ℝ × ℝ | 0 < q.2 ∧ (q.1 - x₀) ^ 2 + q.2 ^ 2 < R ^ 2})
    (hv_bdry : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo (x₀ - R) (x₀ + R)))
    (hv_pde : ∀ x y : ℝ, 0 < y → (x - x₀) ^ 2 + y ^ 2 < R ^ 2 →
      (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, y)) s) x +
        deriv (fun s ↦ deriv (fun r ↦ v (x, r)) s) y) -
        mu1 * deriv (fun r ↦ v (r, y)) x + mu2 * deriv (fun r ↦ v (x, r)) y = 0)
    (hv_bc : ∀ x ∈ Set.Ioo (x₀ - R) (x₀ + R),
      derivWithin (fun r ↦ v (x, r)) (Set.Ici 0) 0 - r0 * deriv (fun r ↦ v (r, 0)) x = 0)
    {p : ℝ × ℝ} (hp2 : 0 ≤ p.2) (hpR : (p.1 - x₀) ^ 2 + p.2 ^ 2 < R ^ 2) :
    ‖((fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2 ∧ (q.1 - x₀) ^ 2 + q.2 ^ 2 < R ^ 2} p
          (1, 0) : ℝ) : ℂ) -
        ((fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2 ∧ (q.1 - x₀) ^ 2 + q.2 ^ 2 < R ^ 2} p
          (0, 1) : ℝ) : ℂ) * Complex.I‖ ≤
      1536 * max (R - Real.sqrt ((p.1 - x₀) ^ 2 + p.2 ^ 2))⁻¹ (300 * M) ^ 3 *
          (∫ q in {q : ℝ × ℝ | 0 < q.2 ∧ (q.1 - x₀) ^ 2 + q.2 ^ 2 < R ^ 2}, |v q|) +
        192 * max (R - Real.sqrt ((p.1 - x₀) ^ 2 + p.2 ^ 2))⁻¹ (300 * M) ^ 2 *
          (∫ x in Set.Ioo (x₀ - R) (x₀ + R), |v (x, 0)|) := by
  let DposR : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ (q.1 - x₀) ^ 2 + q.2 ^ 2 < R ^ 2}
  let DppR : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ (q.1 - x₀) ^ 2 + q.2 ^ 2 < R ^ 2}
  have hDppR_open : IsOpen DppR :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2))
        continuous_const)
  set d : ℝ := R - Real.sqrt ((p.1 - x₀) ^ 2 + p.2 ^ 2)
  have hd_pos : 0 < d := by linarith [(Real.sqrt_lt' hR).mpr hpR]
  set Λ : ℝ := max d⁻¹ (300 * M)
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (inv_pos.mpr hd_pos) (le_max_left _ _)
  set ρ : ℝ := Λ⁻¹; have hρ_pos : 0 < ρ := inv_pos.mpr hΛ_pos
  have hρ_le_d : ρ ≤ d := by
    simpa [ρ, inv_inv] using inv_anti₀ (inv_pos.mpr hd_pos) (le_max_left d⁻¹ (300 * M))
  set A : ℝ := ∫ q in DppR, |v q|; set B : ℝ := ∫ x in Ioo (x₀ - R) (x₀ + R), |v (x, 0)|
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ abs_nonneg _
  by_cases hcase : p.2 < ρ / 2
  · let Dpos : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1}
    let Dpp : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1}
    have hDpp_open : IsOpen Dpp := (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
    let T : ℝ × ℝ → ℝ × ℝ := fun ξ ↦ (p.1, 0) + ρ • ξ; let w : ℝ × ℝ → ℝ := fun ξ ↦ v (T ξ)
    have hT_coord : ∀ ξ : ℝ × ℝ, T ξ = (p.1 + ρ * ξ.1, ρ * ξ.2) := fun ξ ↦ by ext <;> simp [T]
    have hmaps_pos : MapsTo T Dpos DposR := fun ξ ⟨hξ2, hξ1⟩ ↦ by
      rw [hT_coord]; refine ⟨mul_nonneg hρ_pos.le hξ2, ?_⟩
      change (p.1 + ρ * ξ.1 - x₀) ^ 2 + (ρ * ξ.2) ^ 2 < R ^ 2
      rw [show p.1 + ρ * ξ.1 - x₀ = (p.1 - x₀) + ρ * ξ.1 by ring,
        show ρ * ξ.2 = 0 + ρ * ξ.2 by ring]
      have h1 : Real.sqrt ((p.1 - x₀) ^ 2 + 0 ^ 2) ≤ Real.sqrt ((p.1 - x₀) ^ 2 + p.2 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      exact sq_add_sq_triangle (by linarith [scaled_unit_sqrt_lt hρ_pos hξ1])
    have hmaps_pp : MapsTo T Dpp DppR := fun ξ ⟨hξ2, hξ1⟩ ↦ by
      have hq := hmaps_pos ⟨hξ2.le, hξ1⟩; rw [hT_coord] at hq ⊢; exact ⟨mul_pos hρ_pos hξ2, hq.2⟩
    have hmaps_I : MapsTo (fun ξ : ℝ ↦ p.1 + ρ • ξ) (Ioo (-1) 1) (Ioo (x₀ - R) (x₀ + R)) :=
      fun ξ ⟨h1, h2⟩ ↦ by
        have hq := hmaps_pos (x := (ξ, 0)) ⟨le_rfl, by dsimp only; nlinarith⟩
        rw [hT_coord] at hq; have hsq : (p.1 + ρ * ξ - x₀) ^ 2 < R ^ 2 := by simpa using hq.2
        have habs : |p.1 + ρ * ξ - x₀| < R := by
          rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_lt' hR).mpr hsq
        exact ⟨by simp only [smul_eq_mul]; linarith [(abs_lt.mp habs).1],
          by simp only [smul_eq_mul]; linarith [(abs_lt.mp habs).2]⟩
    have hw_cd : ContDiffOn ℝ 2 w Dpos :=
      hv_cd.comp (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn hmaps_pos
    obtain ⟨hw_int, hw_int_le⟩ := integrableOn_affine_rescale hDpp_open.measurableSet
      hDppR_open.measurableSet hv_int (p.1, 0) hρ_pos hmaps_pp
    rw [Module.finrank_prod, Module.finrank_self] at hw_int_le
    obtain ⟨hw_bdry', hw_bdry_le'⟩ := integrableOn_affine_rescale measurableSet_Ioo
      measurableSet_Ioo hv_bdry p.1 hρ_pos hmaps_I
    rw [Module.finrank_self, pow_one] at hw_bdry_le'
    have hweq : (fun ξ : ℝ ↦ w (ξ, 0)) = fun ξ : ℝ ↦ v (p.1 + ρ • ξ, 0) :=
      funext fun ξ ↦ by simp [w, hT_coord]
    have hw_bdry : IntegrableOn (fun ξ : ℝ ↦ w (ξ, 0)) (Ioo (-1) 1) := hweq.symm ▸ hw_bdry'
    have hw_bdry_le : ∫ ξ in Ioo (-1 : ℝ) 1, |w (ξ, 0)| ≤ ρ⁻¹ * B := by
      simpa only [w, hT_coord, mul_zero, smul_eq_mul, B] using hw_bdry_le'
    have hw_pde : ∀ ξ η : ℝ, 0 < η → ξ ^ 2 + η ^ 2 < 1 → driftPDE (ρ * mu1) (ρ * mu2) w ξ η := by
      intro ξ η hη hsq; have hq := hmaps_pp (x := (ξ, η)) ⟨hη, hsq⟩; rw [hT_coord] at hq
      rw [show w = fun q : ℝ × ℝ ↦ v (p.1 + ρ * q.1, 0 + ρ * q.2) by ext q; simp [w, hT_coord]]
      exact affine_rescale_driftPDE (by simpa using hv_pde _ _ hq.1 hq.2)
    have hw_bc : ∀ ξ ∈ Ioo (-1 : ℝ) 1,
        derivWithin (fun t ↦ w (ξ, t)) (Ici 0) 0 - r0 * deriv (fun t ↦ w (t, 0)) ξ = 0 := by
      intro ξ hξ
      have hq_mem : (p.1 + ρ * ξ, (0 : ℝ)) ∈ DposR := by
        simpa [hT_coord] using
          hmaps_pos (x := (ξ, 0)) ⟨le_rfl, by dsimp only; nlinarith [hξ.1, hξ.2]⟩
      have hv_fd := (hv_cd.differentiableOn (by norm_num) _ hq_mem).hasFDerivWithinAt
      have hdy : ∀ c : ℝ, 0 < c → derivWithin (fun t : ℝ ↦ v (p.1 + ρ * ξ, c * t)) (Ici 0) 0 =
          c * fderivWithin ℝ v DposR (p.1 + ρ * ξ, 0) (0, 1) := fun c hc ↦ by
        set δ : ℝ := Real.sqrt (R ^ 2 - (p.1 + ρ * ξ - x₀) ^ 2) / c
        have hδ : 0 < δ := div_pos
          (Real.sqrt_pos.mpr (by have := hq_mem.2; dsimp only at this; nlinarith)) hc
        have hmaps_seg : MapsTo (fun t : ℝ ↦ (p.1 + ρ * ξ, c * t)) (Ico 0 δ) DposR :=
          fun t ht ↦ ⟨mul_nonneg hc.le ht.1, by
            have hct : c * t < Real.sqrt (R ^ 2 - (p.1 + ρ * ξ - x₀) ^ 2) :=
              (lt_div_iff₀' hc).mp ht.2
            have hnn : 0 ≤ R ^ 2 - (p.1 + ρ * ξ - x₀) ^ 2 := by
              have := hq_mem.2; dsimp only at this; nlinarith
            have hsq : (c * t) ^ 2 < R ^ 2 - (p.1 + ρ * ξ - x₀) ^ 2 := by
              nlinarith [mul_nonneg hc.le ht.1, Real.sq_sqrt hnn]
            change (p.1 + ρ * ξ - x₀) ^ 2 + (c * t) ^ 2 < R ^ 2; linarith⟩
        have hlin : HasDerivAt (fun t : ℝ ↦ (p.1 + ρ * ξ, c * t)) ((0 : ℝ), c) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (p.1 + ρ * ξ)).prodMk
            ((hasDerivAt_id (0 : ℝ)).const_mul c)
        have hv_fd0 : HasFDerivWithinAt v (fderivWithin ℝ v DposR (p.1 + ρ * ξ, 0)) DposR
            (p.1 + ρ * ξ, c * (0 : ℝ)) := by rw [mul_zero]; exact hv_fd
        have hd := ((hv_fd0.comp_hasDerivWithinAt 0 hlin.hasDerivWithinAt
          hmaps_seg).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, hδ,
            fun t ht ↦ ⟨ht.2, ht.1⟩⟩)).derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)
        change derivWithin (fun t : ℝ ↦ v (p.1 + ρ * ξ, c * t)) (Ici 0) 0 =
          fderivWithin ℝ v DposR (p.1 + ρ * ξ, 0) ((0 : ℝ), c) at hd
        rw [show ((0 : ℝ), c) = c • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul] at hd
        exact hd
      have hdx : deriv (fun t ↦ w (t, 0)) ξ = ρ * deriv (fun t ↦ v (t, 0)) (p.1 + ρ * ξ) := by
        rw [show (fun t ↦ w (t, 0)) = fun t ↦ v (p.1 + ρ * t, 0) by ext t; simp [w, hT_coord]]
        exact deriv_affine_rescale (fun t ↦ v (t, 0)) p.1 ρ ξ
      have hdy1 : derivWithin (fun t ↦ v (p.1 + ρ * ξ, t)) (Ici 0) 0 =
          fderivWithin ℝ v DposR (p.1 + ρ * ξ, 0) (0, 1) := by simpa using hdy 1 one_pos
      have hdy2 : derivWithin (fun t ↦ w (ξ, t)) (Ici 0) 0 =
          ρ * fderivWithin ℝ v DposR (p.1 + ρ * ξ, 0) (0, 1) := by
        rw [show (fun t ↦ w (ξ, t)) = fun t ↦ v (p.1 + ρ * ξ, ρ * t) by ext t; simp [w, hT_coord]]
        exact hdy ρ hρ_pos
      rw [hdx, hdy2, ← hdy1]
      linear_combination ρ * hv_bc (p.1 + ρ * ξ) (by simpa [smul_eq_mul] using hmaps_I hξ)
    let ξ₀ : ℝ × ℝ := (0, p.2 / ρ)
    have hξ₀_lt : p.2 / ρ < 1 / 2 := (div_lt_iff₀ hρ_pos).mpr (by linarith)
    have hξ₀_mem : ξ₀ ∈ Dpos := ⟨div_nonneg hp2 hρ_pos.le, by nlinarith [div_nonneg hp2 hρ_pos.le]⟩
    have hTξ₀ : T ξ₀ = p := by rw [hT_coord]; ext <;> simp [ξ₀, mul_div_cancel₀ p.2 hρ_pos.ne']
    have hfd_w : fderivWithin ℝ w Dpos ξ₀ = ρ • fderivWithin ℝ v DposR p := by
      have hcomp := (((hv_cd.differentiableOn (by norm_num) (T ξ₀)
        (hmaps_pos hξ₀_mem)).hasFDerivWithinAt).comp ξ₀
        ((((hasFDerivAt_id ξ₀).const_smul ρ).const_add (p.1, 0)).hasFDerivWithinAt) hmaps_pos)
        |>.fderivWithin (uniqueDiffOn_halfDisk ξ₀ hξ₀_mem)
      rw [hTξ₀] at hcomp; change fderivWithin ℝ w Dpos ξ₀ = _ at hcomp
      rw [hcomp]; exact ContinuousLinearMap.ext fun q ↦ by simp [DposR]
    have hcore := unitHalfDisk_oblique_core (scaled_drift_le hd_pos hmu) hw_cd hw_int hw_bdry
      hw_pde hw_bc ξ₀ hξ₀_mem.1 hξ₀_mem.2
    rw [hfd_w] at hcore; simp only [smul_apply, smul_eq_mul] at hcore
    rw [norm_complex_scale hρ_pos] at hcore
    have hwt : (1 / 2 : ℝ) ^ 3 ≤ (1 - Real.sqrt (ξ₀.1 ^ 2 + ξ₀.2 ^ 2)) ^ 3 := by
      rw [show Real.sqrt (ξ₀.1 ^ 2 + ξ₀.2 ^ 2) = p.2 / ρ by
        simp [ξ₀, Real.sqrt_sq (div_nonneg hp2 hρ_pos.le)]]; gcongr; linarith
    have h1 := (mul_le_mul_of_nonneg_right hwt (by positivity)).trans hcore
    have h2 : ρ * ‖((fderivWithin ℝ v DposR p (1, 0) : ℝ) : ℂ) -
          ((fderivWithin ℝ v DposR p (0, 1) : ℝ) : ℂ) * Complex.I‖ ≤
        1536 * ((ρ ^ 2)⁻¹ * A) + 192 * (ρ⁻¹ * B) := by
      have hmul := add_le_add (mul_le_mul_of_nonneg_left hw_int_le (by norm_num : (0 : ℝ) ≤ 192))
        (mul_le_mul_of_nonneg_left hw_bdry_le (by norm_num : (0 : ℝ) ≤ 24))
      linarith
    rw [← mul_le_mul_iff_right₀ hρ_pos]
    exact h2.trans_eq (by simp only [ρ]; field_simp [hΛ_pos.ne'])
  · push Not at hcase
    let Dp : Set (ℝ × ℝ) := {q : ℝ × ℝ | (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < (ρ / 2) ^ 2}
    have hDp_sub : Dp ⊆ DppR := fun q (hq : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < (ρ / 2) ^ 2) ↦ by
      have hq2 : |q.2 - p.2| < ρ / 2 := by
        rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
      refine ⟨by linarith [(abs_lt.mp hq2).1], ?_⟩
      rw [show q.1 - x₀ = (p.1 - x₀) + (q.1 - p.1) by ring, show q.2 = p.2 + (q.2 - p.2) by ring]
      exact sq_add_sq_triangle (by linarith [(Real.sqrt_lt' (by positivity)).mpr hq])
    have hDppR_sub : DppR ⊆ DposR := fun q hq ↦ ⟨le_of_lt hq.1, hq.2⟩
    have hbd := disk_interior_gradient_bound (p₀ := p) (R := ρ / 2) (M := M) (by positivity) hmu
      (hv_cd.mono (hDp_sub.trans hDppR_sub)) (hv_int.mono_set hDp_sub)
      (fun x y hxy ↦
        hv_pde x y (hDp_sub (show (x, y) ∈ Dp from hxy)).1 (hDp_sub (show (x, y) ∈ Dp from hxy)).2)
      (p := p) (by simp [pow_pos (show 0 < ρ / 2 by positivity)])
    have hmem : DposR ∈ 𝓝 p := Filter.mem_of_superset
      (hDppR_open.mem_nhds ⟨by linarith, hpR⟩) hDppR_sub
    have hv_at : DifferentiableAt ℝ v p :=
      (hv_cd.contDiffAt hmem).differentiableAt (by norm_num)
    rw [show deriv (fun r ↦ v (r, p.2)) p.1 = fderivWithin ℝ v DposR p (1, 0) by
        rw [fderivWithin_of_mem_nhds hmem]
        exact (hv_at.hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv,
      show deriv (fun r ↦ v (p.1, r)) p.2 = fderivWithin ℝ v DposR p (0, 1) by
        rw [fderivWithin_of_mem_nhds hmem]
        exact (hv_at.hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv,
      show max (ρ / 2 - Real.sqrt ((p.1 - p.1) ^ 2 + (p.2 - p.2) ^ 2))⁻¹ (300 * M) = 2 * Λ by
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_zero, sub_zero, inv_div, ρ, div_inv_eq_mul]
        exact max_eq_left (by linarith [le_max_right d⁻¹ (300 * M)])] at hbd
    have hint_le : ∫ q in Dp, |v q| ≤ A :=
      setIntegral_mono_set hv_int.abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦ hDp_sub hx)
    have h1 : 96 * (2 * Λ) ^ 3 * ∫ q in Dp, |v q| ≤ 1536 * Λ ^ 3 * A :=
      by nlinarith [pow_pos hΛ_pos 3,
        mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 96 * (2 * Λ) ^ 3)]
    exact hbd.trans (h1.trans (le_add_of_nonneg_right (by positivity)))

/-- Unit-half-disk flat oblique boundary gradient bound under small drift (corollary of
`halfDisk_oblique_gradient_bound`): if `v` is `C²` on `D₁⁺`, integrable on `D₁⁺⁺` and on
`(-1, 1) × {0}`, solves `(1/2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0` with `√(μ₁² + μ₂²) ≤ 1/300`, and
obeys `∂_y^+ v(x, 0) - r₀ ∂_x v(x, 0) = 0`, then on `D₁⁺ ∩ {x² + y² < 1/16}`,
`|∂_x^+ v - i ∂_y^+ v| ≤ 4096 ∫_{D₁⁺⁺} |v| + 512 ∫_{-1}^1 |v(x, 0)|`. -/
theorem unitHalfDisk_oblique_gradient_bound {r0 mu1 mu2 : ℝ}
    (hmu : Real.sqrt (mu1 ^ 2 + mu2 ^ 2) ≤ 1 / 300) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1})
    (hv_int : IntegrableOn v {p : ℝ × ℝ | 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1})
    (hv_bdry : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo (-1) 1))
    (hv_pde : ∀ x y : ℝ, 0 < y → x ^ 2 + y ^ 2 < 1 →
      (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, y)) s) x +
        deriv (fun s ↦ deriv (fun r ↦ v (x, r)) s) y) -
        mu1 * deriv (fun r ↦ v (r, y)) x + mu2 * deriv (fun r ↦ v (x, r)) y = 0)
    (hv_bc : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      derivWithin (fun r ↦ v (x, r)) (Set.Ici 0) 0 - r0 * deriv (fun r ↦ v (r, 0)) x = 0) :
    ∀ p : ℝ × ℝ, 0 ≤ p.2 → p.1 ^ 2 + p.2 ^ 2 < 1 / 16 →
      ‖((fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1} p (1, 0) : ℝ) : ℂ) -
          ((fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1} p (0, 1) : ℝ) : ℂ) *
            Complex.I‖ ≤
        4096 * (∫ q in {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1}, |v q|) +
          512 * (∫ x in Set.Ioo (-1 : ℝ) 1, |v (x, 0)|) := by
  intro p hp2 hp16
  have h := halfDisk_oblique_gradient_bound (x₀ := 0) (R := 1) (M := 1 / 300)
    zero_lt_one hmu (by simpa using hv_cd) (by simpa using hv_int)
    (by simpa using hv_bdry) (fun x y hy hxy ↦ hv_pde x y hy (by simpa using hxy))
    (fun x hx ↦ hv_bc x (by simpa using hx)) hp2 (by simpa using lt_trans hp16 (by norm_num))
  simp only [sub_zero, zero_sub, zero_add, one_pow] at h
  have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < 1 / 4 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hΛ : max (1 - Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ (300 * (1 / 300 : ℝ)) ≤ 4 / 3 :=
    max_le ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) (by norm_num)
  have hΛ_nn : 0 ≤ max (1 - Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ (300 * (1 / 300 : ℝ)) :=
    le_trans (by norm_num) (le_max_right _ _)
  have hA_nn : 0 ≤ ∫ q in {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1}, |v q| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ ∫ x in Ioo (-1 : ℝ) 1, |v (x, 0)| := integral_nonneg fun _ ↦ abs_nonneg _
  nlinarith [pow_le_pow_left₀ hΛ_nn hΛ 3, pow_le_pow_left₀ hΛ_nn hΛ 2]

end

end PaperLib.Analysis.PDE
