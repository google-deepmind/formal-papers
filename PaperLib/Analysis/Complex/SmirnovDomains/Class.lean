/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Jordan
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Poisson

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Bounded Analytic Functions, Outer Functions, Carathéodory–Riemann Domains, and Smirnov Class $E^1$

This module defines the classical Hardy–Smirnov boundary-value objects on rectifiable Jordan domains
in $\mathbb{C}$: the open unit disc $\mathbb{D}$, conformal level curves, $H^\infty(\Omega)$,
Stolz cones, nontangential boundary traces, outer functions, Carathéodory–Riemann conformal Jordan
parametrizations, positively oriented Jordan domains, the classical Smirnov class $E^1(\Omega)$
(Duren, Sec. 10.1), and Smirnov domains, together with unit-disc witnesses and non-tautology
counterexamples.

## Main declarations

- `PaperLib.SmirnovDomains.unitDisc`, `PaperLib.SmirnovDomains.unitCircleCurve`,
  `PaperLib.SmirnovDomains.scaledCircleCurve`,
  `PaperLib.SmirnovDomains.conformalLevelCurve`: the open unit disc $\mathbb{D}$, standard circle
  parametrizations
  on $[0, 2\pi]$, conformal level curves, and Cauchy integral formulas on level curves.
- `PaperLib.SmirnovDomains.MemHInfty`, `PaperLib.SmirnovDomains.hInftyNorm`: $H^\infty(\Omega)$ and
  supremum norm
  $\|f\|_{H^\infty(\Omega)}$.
- `PaperLib.SmirnovDomains.domainStolzCone`, `PaperLib.SmirnovDomains.HasNontangentialLimitAt`,
  `PaperLib.SmirnovDomains.HasBoundaryTrace`: Stolz
  cones, nontangential limits, and arc-length a.e. boundary traces.
- `PaperLib.SmirnovDomains.unitDiscRadialLimit`, `PaperLib.SmirnovDomains.poissonKernel`,
  `PaperLib.SmirnovDomains.poissonDefect`,
  `PaperLib.SmirnovDomains.IsOuterFunction`: radial boundary values, Poisson kernel and defect, and
  outer functions
  on $\mathbb{D}$.
- `PaperLib.SmirnovDomains.IsConformalJordanParametrization`,
  `PaperLib.SmirnovDomains.IsPositivelyOrientedJordanDomain`,
  `PaperLib.SmirnovDomains.MemSmirnovClass`, `PaperLib.SmirnovDomains.IsSmirnovDomain`:
  Carathéodory–Riemann conformal Jordan
  parametrizations, positively oriented rectifiable Jordan domains, the classical Smirnov class
  $E^1(\Omega)$ (Duren, Sec. 10.1), and Smirnov domains.
- Unit-disc witnesses (`PaperLib.SmirnovDomains.isLavrentievCurve_unitCircleCurve`,
  `PaperLib.SmirnovDomains.isConformalJordanParametrization_unitCircleCurve_id`,
  `PaperLib.SmirnovDomains.isOuterFunction_const_one`,
  `PaperLib.SmirnovDomains.isPositivelyOrientedJordanDomain_unitCircleCurve`,
  `PaperLib.SmirnovDomains.isSmirnovDomain_unitCircleCurve`,
  `PaperLib.SmirnovDomains.memSmirnovClass_unitDisc_const`,
  `PaperLib.SmirnovDomains.windingNumber_unitCircleCurve_zero`) and non-tautology counterexamples
  (`PaperLib.SmirnovDomains.not_isOuterFunction_zero`,
  `PaperLib.SmirnovDomains.not_memHInfty_inv_one_sub_unitDisc`).

## References

* Maria F. Gamal', *On existence of hyperinvariant subspaces for quasinilpotent operators with a
  nonsymmetry in the growth of the resolvent*, arXiv:2404.04348 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Unit disc, circle curves, and conformal level curves -/

section UnitDiscAndCircles

/-- The open unit disc $\mathbb{D} = \{z \in \mathbb{C} \mid \|z\| < 1\}$. -/
@[expose] def unitDisc : Set ℂ := {z : ℂ | ‖z‖ < 1}

@[simp, grind =]
theorem mem_unitDisc_iff {z : ℂ} : z ∈ unitDisc ↔ ‖z‖ < 1 := Iff.rfl

theorem unitDisc_eq_ball : unitDisc = Metric.ball (0 : ℂ) 1 := by
  ext z; simp [unitDisc]

theorem isOpen_unitDisc : IsOpen unitDisc := by
  rw [unitDisc_eq_ball]; exact Metric.isOpen_ball

theorem zero_mem_unitDisc : (0 : ℂ) ∈ unitDisc := by
  simp [unitDisc]

theorem closure_unitDisc : closure unitDisc = Metric.closedBall (0 : ℂ) 1 := by
  rw [unitDisc_eq_ball, closure_ball (0 : ℂ) one_ne_zero]

/-- The standard positively oriented unit circle parametrization $t \mapsto e^{it}$. -/
@[expose] noncomputable def unitCircleCurve (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem unitCircleCurve_apply (t : ℝ) : unitCircleCurve t = Complex.exp (t * Complex.I) := rfl

@[simp]
theorem unitCircleCurve_zero : unitCircleCurve 0 = 1 := by simp [unitCircleCurve]

@[simp]
theorem unitCircleCurve_two_pi : unitCircleCurve (2 * Real.pi) = 1 := by
  simp [unitCircleCurve, Complex.exp_two_pi_mul_I]

@[simp]
theorem norm_unitCircleCurve (t : ℝ) : ‖unitCircleCurve t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

theorem unitCircleCurve_eq_circleMap : unitCircleCurve = circleMap 0 1 := by
  ext t; simp [unitCircleCurve, circleMap]

/-- Explicit derivative of `unitCircleCurve` at $t$: $\frac{d}{dt} e^{it} = i e^{it}$. -/
theorem hasDerivAt_unitCircleCurve (t : ℝ) :
    HasDerivAt unitCircleCurve (Complex.I * unitCircleCurve t) t := by
  rw [unitCircleCurve_eq_circleMap]
  simpa [circleMap, mul_comm] using hasDerivAt_circleMap 0 1 t

theorem deriv_unitCircleCurve (t : ℝ) :
    deriv unitCircleCurve t = Complex.I * unitCircleCurve t :=
  (hasDerivAt_unitCircleCurve t).deriv

/-- Scaled circle parametrization $t \mapsto r e^{it}$. -/
@[expose] noncomputable def scaledCircleCurve (r : ℝ) (t : ℝ) : ℂ := (r : ℂ) * Complex.exp (t *
Complex.I)

@[simp]
theorem scaledCircleCurve_apply (r t : ℝ) :
    scaledCircleCurve r t = (r : ℂ) * Complex.exp (t * Complex.I) := rfl

theorem scaledCircleCurve_eq_circleMap (r : ℝ) : scaledCircleCurve r = circleMap 0 r := by
  ext t; simp [scaledCircleCurve, circleMap]

@[simp]
theorem scaledCircleCurve_one : scaledCircleCurve 1 = unitCircleCurve := by
  ext t; simp [scaledCircleCurve, unitCircleCurve]

theorem norm_scaledCircleCurve {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖scaledCircleCurve r t‖ = r := by
  rw [scaledCircleCurve_eq_circleMap, norm_circleMap_zero, abs_of_nonneg hr]

theorem scaledCircleCurve_mem_unitDisc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    scaledCircleCurve r t ∈ unitDisc := by
  rw [mem_unitDisc_iff, norm_scaledCircleCurve hr0]; exact hr1

/-- Explicit derivative of `scaledCircleCurve r` at $t$. -/
theorem hasDerivAt_scaledCircleCurve (r t : ℝ) :
    HasDerivAt (scaledCircleCurve r) (deriv (circleMap 0 r) t) t := by
  rw [scaledCircleCurve_eq_circleMap]
  exact (differentiable_circleMap 0 r t).hasDerivAt

theorem deriv_scaledCircleCurve (r t : ℝ) :
    deriv (scaledCircleCurve r) t = (r : ℂ) * Complex.exp (t * Complex.I) * Complex.I := by
  rw [scaledCircleCurve_eq_circleMap, deriv_circleMap, circleMap, zero_add]

/-- Conformal level curve $t \mapsto \varphi(r e^{it})$. -/
@[expose] noncomputable def conformalLevelCurve (φ : ℂ → ℂ) (r : ℝ) (t : ℝ) : ℂ :=
  φ (scaledCircleCurve r t)

@[simp]
theorem conformalLevelCurve_apply (φ : ℂ → ℂ) (r t : ℝ) :
    conformalLevelCurve φ r t = φ (scaledCircleCurve r t) := rfl

@[simp]
theorem conformalLevelCurve_id (r : ℝ) : conformalLevelCurve id r = scaledCircleCurve r := rfl

theorem lipschitzWith_unitCircleCurve : LipschitzWith 1 unitCircleCurve :=
  lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_unitCircleCurve t).differentiableAt)
    fun t ↦ by
      rw [deriv_unitCircleCurve, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_mul,
        Complex.norm_I, norm_unitCircleCurve, one_mul]

/-- `unitCircleCurve` is a rectifiable path on $[0, 2\pi]$. -/
theorem isRectifiablePath_unitCircleCurve :
    IsRectifiablePath unitCircleCurve 0 (2 * Real.pi) :=
  isRectifiablePath_of_lipschitzOnWith Real.two_pi_pos
    (lipschitzWith_unitCircleCurve.lipschitzOnWith (s := Icc 0 (2 * Real.pi)))

/-- For every radius $r \in \mathbb{R}$, `scaledCircleCurve r` is a rectifiable path on
$[0, 2\pi]$. -/
theorem isRectifiablePath_scaledCircleCurve (r : ℝ) :
    IsRectifiablePath (scaledCircleCurve r) 0 (2 * Real.pi) :=
  isRectifiablePath_of_hasDerivAt_continuousOn Real.two_pi_pos
    (fun t _ ↦ (hasDerivAt_scaledCircleCurve r t).congr_deriv (by
      rw [← scaledCircleCurve_eq_circleMap, deriv_scaledCircleCurve]))
    (by fun_prop : Continuous fun t : ℝ ↦
      (r : ℂ) * Complex.exp (t * Complex.I) * Complex.I).continuousOn

/-- `unitCircleCurve` is a rectifiable Jordan curve on $[0, 2\pi]$. -/
theorem isRectifiableJordanCurve_unitCircleCurve :
    IsRectifiableJordanCurve unitCircleCurve 0 (2 * Real.pi) := by
  have hinj : InjOn unitCircleCurve (Ico 0 (2 * Real.pi)) := by
    rw [unitCircleCurve_eq_circleMap]
    exact injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)
  exact ⟨⟨Real.two_pi_pos, isRectifiablePath_unitCircleCurve.continuousOn, by simp, hinj⟩,
    isRectifiablePath_unitCircleCurve⟩

/-- For every radius $r > 0$, `scaledCircleCurve r` is a rectifiable Jordan curve on $[0, 2\pi]$. -/
theorem isRectifiableJordanCurve_scaledCircleCurve {r : ℝ} (hr : 0 < r) :
    IsRectifiableJordanCurve (scaledCircleCurve r) 0 (2 * Real.pi) := by
  have hclosed : scaledCircleCurve r 0 = scaledCircleCurve r (2 * Real.pi) := by
    simp [scaledCircleCurve, Complex.exp_two_pi_mul_I]
  have hinj : InjOn (scaledCircleCurve r) (Ico 0 (2 * Real.pi)) := by
    rw [scaledCircleCurve_eq_circleMap]
    exact injOn_circleMap_of_abs_sub_le' hr.ne' (by linarith)
  exact ⟨⟨Real.two_pi_pos, (isRectifiablePath_scaledCircleCurve r).continuousOn, hclosed, hinj⟩,
    isRectifiablePath_scaledCircleCurve r⟩

/-- The image of $[0, 2\pi]$ under `unitCircleCurve` is the unit circle `sphere 0 1`. -/
theorem image_unitCircleCurve_Icc :
    unitCircleCurve '' Icc 0 (2 * Real.pi) = sphere (0 : ℂ) 1 := by
  rw [unitCircleCurve_eq_circleMap]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, -, rfl⟩
    simp [circleMap]
  · intro z hz
    have hmem : z ∈ circleMap (0 : ℂ) 1 '' Ioc 0 (2 * Real.pi) := by
      rwa [image_circleMap_Ioc, abs_one]
    exact image_mono Ioc_subset_Icc_self hmem

/-- The bounded complementary domain of `unitCircleCurve '' Icc 0 (2 * Real.pi)` is `unitDisc`. -/
theorem boundedComponent_unitCircleCurve :
    boundedComponent (unitCircleCurve '' Icc 0 (2 * Real.pi)) = unitDisc := by
  rw [image_unitCircleCurve_Icc]
  have hfr : frontier unitDisc = sphere (0 : ℂ) 1 := by
    rw [unitDisc_eq_ball, frontier_ball (0 : ℂ) one_ne_zero]
  rw [← hfr]
  refine boundedComponent_frontier_eq_of_isConnected isOpen_unitDisc
    (by rw [unitDisc_eq_ball]; exact isBounded_ball) ?_
  rw [closure_unitDisc]
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  exact (TauCeti.isPathConnected_compl_closedBall hrank (0 : ℂ) 1).isConnected.isPreconnected

/-- The contour integral along `scaledCircleCurve r` over $[0, 2\pi]$ coincides with Mathlib's
circle integral $\oint_{C(0, r)} f(z)\,dz$. -/
theorem contourIntegral_scaledCircleCurve_eq_circleIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (r : ℝ) (f : ℂ → E) :
    contourIntegral (scaledCircleCurve r) 0 (2 * Real.pi) f = ∮ z in C(0, r), f z := by
  have hlip : ∃ C : ℝ≥0, LipschitzOnWith C (scaledCircleCurve r) (Icc 0 (2 * Real.pi)) := by
    refine ⟨Real.toNNReal |r|, Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
      (fun t _ ↦ (hasDerivAt_scaledCircleCurve r t).hasDerivWithinAt) fun t _ ↦ ?_⟩
    rw [← scaledCircleCurve_eq_circleMap, deriv_scaledCircleCurve, ← NNReal.coe_le_coe,
      coe_nnNorm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
    exact Real.le_coe_toNNReal |r|
  obtain ⟨C, hC⟩ := hlip
  rw [contourIntegral_eq_intervalIntegral_of_lipschitzOnWith Real.two_pi_pos.le hC]
  simp only [scaledCircleCurve_eq_circleMap, circleIntegral]

/-- Chain-rule derivative of `conformalLevelCurve φ r` for $0 \le r < 1$. -/
theorem hasDerivAt_conformalLevelCurve {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ unitDisc)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (conformalLevelCurve φ r)
      (deriv (scaledCircleCurve r) t * deriv φ (scaledCircleCurve r t)) t := by
  have hmem : scaledCircleCurve r t ∈ unitDisc := scaledCircleCurve_mem_unitDisc hr0 hr1 t
  have hφ_at : HasDerivAt φ (deriv φ (scaledCircleCurve r t)) (scaledCircleCurve r t) :=
    (hφ.differentiableAt (isOpen_unitDisc.mem_nhds hmem)).hasDerivAt
  have hr_at : HasDerivAt (scaledCircleCurve r) (deriv (scaledCircleCurve r) t) t := by
    rw [scaledCircleCurve_eq_circleMap]
    exact (differentiable_circleMap 0 r t).hasDerivAt
  exact (hφ_at.scomp t hr_at).congr_deriv
    (smul_eq_mul (deriv (scaledCircleCurve r) t) (deriv φ (scaledCircleCurve r t)))

/-- For $\varphi$ holomorphic on $\mathbb{D}$ and $0 \le r < 1$, `conformalLevelCurve φ r` is a
rectifiable path on $[0, 2\pi]$. -/
theorem isRectifiablePath_conformalLevelCurve {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ unitDisc)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsRectifiablePath (conformalLevelCurve φ r) 0 (2 * Real.pi) := by
  refine isRectifiablePath_of_hasDerivAt_continuousOn Real.two_pi_pos
    (fun t _ ↦ hasDerivAt_conformalLevelCurve hφ hr0 hr1 t) ?_
  have h1 : ContinuousOn (fun t ↦ deriv (scaledCircleCurve r) t) (Icc 0 (2 * Real.pi)) := by
    simp_rw [deriv_scaledCircleCurve]
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (r : ℂ) * Complex.exp (t * Complex.I) * Complex.I).continuousOn
  have h2 : ContinuousOn (fun t ↦ deriv φ (scaledCircleCurve r t)) (Icc 0 (2 * Real.pi)) :=
    (hφ.deriv isOpen_unitDisc).continuousOn.comp
      (by unfold scaledCircleCurve; fun_prop : Continuous (scaledCircleCurve r)).continuousOn
      fun t _ ↦ scaledCircleCurve_mem_unitDisc hr0 hr1 t
  exact h1.mul h2

/-- The contour integral along `conformalLevelCurve φ r` over $[0, 2\pi]$ equals the circle
integral $\oint_{C(0, r)} \varphi'(\zeta) \cdot f(\varphi(\zeta))\,d\zeta$. -/
theorem contourIntegral_conformalLevelCurve_eq_circleIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ unitDisc) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : ℂ → E) :
    contourIntegral (conformalLevelCurve φ r) 0 (2 * Real.pi) f =
      ∮ ζ in C(0, r), (deriv φ ζ) • f (φ ζ) := by
  have h1 : ContinuousOn (fun t ↦ deriv (scaledCircleCurve r) t) (Icc 0 (2 * Real.pi)) := by
    simp_rw [deriv_scaledCircleCurve]
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (r : ℂ) * Complex.exp (t * Complex.I) * Complex.I).continuousOn
  have h2 : ContinuousOn (fun t ↦ deriv φ (scaledCircleCurve r t)) (Icc 0 (2 * Real.pi)) :=
    (hφ.deriv isOpen_unitDisc).continuousOn.comp
      (by unfold scaledCircleCurve; fun_prop : Continuous (scaledCircleCurve r)).continuousOn
      fun t _ ↦ scaledCircleCurve_mem_unitDisc hr0 hr1 t
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (h1.mul h2)
  have hlip : LipschitzOnWith (Real.toNNReal M) (conformalLevelCurve φ r)
      (Icc 0 (2 * Real.pi)) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
      (fun t _ ↦ (hasDerivAt_conformalLevelCurve hφ hr0 hr1 t).hasDerivWithinAt) fun t ht ↦ ?_
    exact_mod_cast (hM t ht).trans (Real.le_coe_toNNReal M)
  rw [contourIntegral_eq_intervalIntegral_of_lipschitzOnWith Real.two_pi_pos.le hlip,
    ← contourIntegral_scaledCircleCurve_eq_circleIntegral r (fun ζ ↦ (deriv φ ζ) • f (φ ζ))]
  have hlip_s : ∃ C : ℝ≥0, LipschitzOnWith C (scaledCircleCurve r) (Icc 0 (2 * Real.pi)) := by
    refine ⟨Real.toNNReal |r|, Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
      (fun t _ ↦ (hasDerivAt_scaledCircleCurve r t).hasDerivWithinAt) fun t _ ↦ ?_⟩
    rw [← scaledCircleCurve_eq_circleMap, deriv_scaledCircleCurve, ← NNReal.coe_le_coe,
      coe_nnNorm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
    exact Real.le_coe_toNNReal |r|
  obtain ⟨Cs, hCs⟩ := hlip_s
  rw [contourIntegral_eq_intervalIntegral_of_lipschitzOnWith Real.two_pi_pos.le hCs]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [(hasDerivAt_conformalLevelCurve hφ hr0 hr1 t).deriv, conformalLevelCurve_apply, mul_smul]

private theorem dslope_ne_zero_of_injOn {φ : ℂ → ℂ} (hφ_inj : InjOn φ unitDisc)
    (hφ_deriv : ∀ z ∈ unitDisc, deriv φ z ≠ 0) {ζ₀ ζ : ℂ} (hζ₀ : ζ₀ ∈ unitDisc)
    (hζ : ζ ∈ unitDisc) : dslope φ ζ₀ ζ ≠ 0 := by
  by_cases h : ζ = ζ₀
  · rw [h, dslope_same]
    exact hφ_deriv ζ₀ hζ₀
  · rw [dslope_of_ne _ h, slope_def_field, div_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr (hφ_inj.ne hζ hζ₀ h), sub_ne_zero.mpr h⟩

/-- Interior Cauchy integral formula on a conformal level curve: if $\varphi$ maps $\mathbb{D}$
conformally onto $\Omega$, $f$ is holomorphic on $\Omega$, and $\|\zeta_0\| < r < 1$, then
$\frac{1}{2\pi i} \int_{\Gamma_r} \frac{f(z)}{z - \varphi(\zeta_0)}\,dz = f(\varphi(\zeta_0))$. -/
theorem cauchyIntegral_conformalLevelCurve_eq {φ f : ℂ → ℂ} {Ω : Set ℂ}
    (hφ_inj : InjOn φ unitDisc) (hφ_diff : DifferentiableOn ℂ φ unitDisc)
    (hφ_deriv : ∀ z ∈ unitDisc, deriv φ z ≠ 0) (hφ_img : φ '' unitDisc = Ω)
    (hf_diff : DifferentiableOn ℂ f Ω) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ unitDisc)
    {r : ℝ} (hr_gt : ‖ζ₀‖ < r) (hr1 : r < 1) :
    (2 * Real.pi * Complex.I)⁻¹ *
      contourIntegral (conformalLevelCurve φ r) 0 (2 * Real.pi) (fun z ↦ f z / (z - φ ζ₀)) =
      f (φ ζ₀) := by
  have hr0 : 0 ≤ r := (norm_nonneg ζ₀).trans hr_gt.le
  have hsub : closedBall (0 : ℂ) r ⊆ unitDisc := unitDisc_eq_ball.symm ▸ closedBall_subset_ball hr1
  have hmaps : MapsTo φ unitDisc Ω := fun z hz ↦ hφ_img ▸ ⟨z, hz, rfl⟩
  have hF_diff : DifferentiableOn ℂ (fun ζ ↦ deriv φ ζ * f (φ ζ)) unitDisc :=
    (hφ_diff.deriv isOpen_unitDisc).mul (hf_diff.comp hφ_diff hmaps)
  set g : ℂ → ℂ := fun ζ ↦ (deriv φ ζ * f (φ ζ)) * (dslope φ ζ₀ ζ)⁻¹
  have hg_cont : ContinuousOn g (closedBall 0 r) := by
    have hcont_dslope : ContinuousOn (dslope φ ζ₀) (closedBall 0 r) :=
      (continuousOn_dslope (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hr_gt))).mpr
        ⟨(hφ_diff.mono hsub).continuousOn, hφ_diff.differentiableAt (isOpen_unitDisc.mem_nhds hζ₀)⟩
    exact (hF_diff.mono hsub).continuousOn.mul
      (hcont_dslope.inv₀ fun ζ hζ ↦ dslope_ne_zero_of_injOn hφ_inj hφ_deriv hζ₀ (hsub hζ))
  have hg_diff : ∀ ζ ∈ ball (0 : ℂ) r \ {ζ₀}, DifferentiableAt ℂ g ζ := by
    intro ζ hζ
    have h_in : ζ ∈ unitDisc := unitDisc_eq_ball.symm ▸ (ball_subset_ball hr1.le) hζ.1
    have hdiff_dslope : DifferentiableAt ℂ (dslope φ ζ₀) ζ :=
      (differentiableAt_dslope_of_ne hζ.2).mpr
        (hφ_diff.differentiableAt (isOpen_unitDisc.mem_nhds h_in))
    exact (hF_diff.differentiableAt (isOpen_unitDisc.mem_nhds h_in)).mul
      (hdiff_dslope.inv (dslope_ne_zero_of_injOn hφ_inj hφ_deriv hζ₀ h_in))
  have h_cauchy :=
    Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (countable_singleton ζ₀) (mem_ball_zero_iff.mpr hr_gt) hg_cont hg_diff
  have hg_ζ₀ : g ζ₀ = f (φ ζ₀) := by
    simp only [g, dslope_same]
    rw [mul_comm (deriv φ ζ₀), mul_inv_cancel_right₀ (hφ_deriv ζ₀ hζ₀)]
  have h_congr : EqOn (fun ζ ↦ (ζ - ζ₀)⁻¹ • g ζ)
      (fun ζ ↦ (deriv φ ζ) • (f (φ ζ) / (φ ζ - φ ζ₀))) (sphere 0 r) := by
    intro ζ hζ
    have hne : ζ ≠ ζ₀ := by
      intro heq
      rw [heq, mem_sphere_zero_iff_norm] at hζ
      exact hr_gt.ne hζ
    simp only [g, smul_eq_mul, dslope_of_ne _ hne, slope_def_field, inv_div]
    calc
      (ζ - ζ₀)⁻¹ * (deriv φ ζ * f (φ ζ) * ((ζ - ζ₀) / (φ ζ - φ ζ₀))) =
          ((ζ - ζ₀)⁻¹ * (ζ - ζ₀)) * (deriv φ ζ * (f (φ ζ) / (φ ζ - φ ζ₀))) := by ring
      _ = deriv φ ζ * (f (φ ζ) / (φ ζ - φ ζ₀)) := by
        rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  rw [contourIntegral_conformalLevelCurve_eq_circleIntegral hφ_diff hr0 hr1,
    ← circleIntegral.integral_congr hr0 h_congr, ← smul_eq_mul, h_cauchy, hg_ζ₀]

/-- Exterior Cauchy–Goursat theorem on a conformal level curve: if $\varphi$ maps $\mathbb{D}$
conformally onto $\Omega$, $f$ is holomorphic on $\Omega$, and $w \notin \overline{\Omega}$, then
$\int_{\Gamma_r} \frac{f(z)}{z - w}\,dz = 0$ for every $0 \le r < 1$. -/
theorem cauchyIntegral_conformalLevelCurve_eq_zero {φ f : ℂ → ℂ} {Ω : Set ℂ}
    (hφ_diff : DifferentiableOn ℂ φ unitDisc) (hφ_img : φ '' unitDisc = Ω)
    (hf_diff : DifferentiableOn ℂ f Ω) {w : ℂ} (hw : w ∈ (closure Ω)ᶜ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    contourIntegral (conformalLevelCurve φ r) 0 (2 * Real.pi) (fun z ↦ f z / (z - w)) = 0 := by
  rw [contourIntegral_conformalLevelCurve_eq_circleIntegral hφ_diff hr0 hr1]
  have hmaps : MapsTo φ unitDisc Ω := fun z hz ↦ hφ_img ▸ ⟨z, hz, rfl⟩
  have hne : ∀ z ∈ unitDisc, φ z - w ≠ 0 := by
    intro z hz heq
    exact hw (subset_closure (sub_eq_zero.mp heq ▸ hmaps hz))
  have hG_diff : DifferentiableOn ℂ (fun ζ ↦ deriv φ ζ * (f (φ ζ) / (φ ζ - w))) unitDisc :=
    (hφ_diff.deriv isOpen_unitDisc).mul
      ((hf_diff.comp hφ_diff hmaps).div (hφ_diff.sub (differentiableOn_const w)) hne)
  have hsub : closure (ball (0 : ℂ) r) ⊆ unitDisc :=
    closure_ball_subset_closedBall.trans (unitDisc_eq_ball.symm ▸ closedBall_subset_ball hr1)
  simpa only [smul_eq_mul] using ((hG_diff.mono hsub).diffContOnCl).circleIntegral_eq_zero hr0

end UnitDiscAndCircles

/-! ### 2. $H^\infty(\Omega)$, Stolz cones, outer functions, and Smirnov class $E^1(\Omega)$ -/

section BoundedAnalyticAndBoundary

/-- A function $f$ lies in $H^\infty(\Omega)$ if it is holomorphic and norm-bounded on $\Omega$. -/
@[expose] def MemHInfty (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ BddAbove ((fun z ↦ ‖f z‖) '' Ω)

@[simp, grind =]
theorem memHInfty_iff (Ω : Set ℂ) (f : ℂ → ℂ) :
    MemHInfty Ω f ↔ DifferentiableOn ℂ f Ω ∧ BddAbove ((fun z ↦ ‖f z‖) '' Ω) := Iff.rfl

/-- The supremum norm $\|f\|_{H^\infty(\Omega)} = \sup_{z \in \Omega} \|f(z)\|$. -/
@[expose] noncomputable def hInftyNorm (Ω : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' Ω)

theorem hInftyNorm_def (Ω : Set ℂ) (f : ℂ → ℂ) :
    hInftyNorm Ω f = sSup ((fun z ↦ ‖f z‖) '' Ω) := rfl

variable {Ω : Set ℂ} {f g : ℂ → ℂ}

theorem MemHInfty.differentiableOn (hf : MemHInfty Ω f) : DifferentiableOn ℂ f Ω := hf.1

theorem MemHInfty.bddAbove (hf : MemHInfty Ω f) : BddAbove ((fun z ↦ ‖f z‖) '' Ω) := hf.2

theorem MemHInfty.mono {Ω₁ : Set ℂ} (hf : MemHInfty Ω f) (hsub : Ω₁ ⊆ Ω) : MemHInfty Ω₁ f :=
  ⟨hf.1.mono hsub, hf.2.mono (image_mono hsub)⟩

theorem memHInfty_of_norm_le (M : ℝ) (hf : DifferentiableOn ℂ f Ω) (hM : ∀ z ∈ Ω, ‖f z‖ ≤ M) :
    MemHInfty Ω f := ⟨hf, ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩⟩

theorem hInftyNorm_nonneg (Ω : Set ℂ) (f : ℂ → ℂ) : 0 ≤ hInftyNorm Ω f :=
  Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

theorem norm_le_hInftyNorm (hf : MemHInfty Ω f) {z : ℂ} (hz : z ∈ Ω) :
    ‖f z‖ ≤ hInftyNorm Ω f := le_csSup hf.2 ⟨z, hz, rfl⟩

theorem hInftyNorm_le {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ Ω, ‖f z‖ ≤ M) : hInftyNorm Ω f ≤ M :=
  Real.sSup_le (fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ h z hz) hM

theorem hInftyNorm_eq_zero_iff (hf : MemHInfty Ω f) :
    hInftyNorm Ω f = 0 ↔ ∀ z ∈ Ω, f z = 0 :=
  ⟨fun h0 z hz ↦ norm_le_zero_iff.mp (h0 ▸ norm_le_hInftyNorm hf hz),
   fun h0 ↦ le_antisymm (hInftyNorm_le le_rfl fun z hz ↦ by simp [h0 z hz]) (hInftyNorm_nonneg Ω f)⟩

theorem memHInfty_const (Ω : Set ℂ) (c : ℂ) : MemHInfty Ω (fun _ ↦ c) :=
  memHInfty_of_norm_le ‖c‖ (differentiableOn_const c) fun _ _ ↦ le_rfl

theorem memHInfty_id_of_isBounded (hΩ : Bornology.IsBounded Ω) : MemHInfty Ω id := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  exact memHInfty_of_norm_le R differentiableOn_id fun _ hz ↦ mem_closedBall_zero_iff.mp (hR hz)

theorem MemHInfty.add (hf : MemHInfty Ω f) (hg : MemHInfty Ω g) :
    MemHInfty Ω (fun z ↦ f z + g z) :=
  memHInfty_of_norm_le (hInftyNorm Ω f + hInftyNorm Ω g) (hf.1.add hg.1) fun _ hz ↦
    (norm_add_le _ _).trans (add_le_add (norm_le_hInftyNorm hf hz) (norm_le_hInftyNorm hg hz))

theorem MemHInfty.neg (hf : MemHInfty Ω f) : MemHInfty Ω (fun z ↦ -f z) :=
  memHInfty_of_norm_le (hInftyNorm Ω f) hf.1.neg fun _ hz ↦ by
    simpa only [norm_neg] using norm_le_hInftyNorm hf hz

theorem MemHInfty.sub (hf : MemHInfty Ω f) (hg : MemHInfty Ω g) :
    MemHInfty Ω (fun z ↦ f z - g z) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem MemHInfty.mul (hf : MemHInfty Ω f) (hg : MemHInfty Ω g) :
    MemHInfty Ω (fun z ↦ f z * g z) :=
  memHInfty_of_norm_le (hInftyNorm Ω f * hInftyNorm Ω g) (hf.1.mul hg.1) fun _ hz ↦
    (norm_mul _ _).le.trans (mul_le_mul (norm_le_hInftyNorm hf hz) (norm_le_hInftyNorm hg hz)
      (norm_nonneg _) (hInftyNorm_nonneg Ω f))

theorem MemHInfty.smul (c : ℂ) (hf : MemHInfty Ω f) : MemHInfty Ω (fun z ↦ c • f z) :=
  (memHInfty_const Ω c).mul hf

theorem MemHInfty.pow (hf : MemHInfty Ω f) (n : ℕ) : MemHInfty Ω (f ^ n) :=
  memHInfty_of_norm_le (hInftyNorm Ω f ^ n) (hf.1.pow n) fun _ hz ↦ by
    simpa only [Pi.pow_apply, norm_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_hInftyNorm hf hz) n

/-- The Stolz cone in $\Omega$ at $\zeta$ with aperture $M$:
$\{z \in \Omega \mid \|z - \zeta\| < M \cdot \mathrm{dist}(z, \Omega^c)\}$. -/
@[expose] def domainStolzCone (Ω : Set ℂ) (M : ℝ) (ζ : ℂ) : Set ℂ :=
  {z ∈ Ω | ‖z - ζ‖ < M * infDist z Ωᶜ}

@[simp, grind =]
theorem mem_domainStolzCone_iff {Ω : Set ℂ} {M : ℝ} {ζ z : ℂ} :
    z ∈ domainStolzCone Ω M ζ ↔ z ∈ Ω ∧ ‖z - ζ‖ < M * infDist z Ωᶜ := Iff.rfl

theorem domainStolzCone_subset (Ω : Set ℂ) (M : ℝ) (ζ : ℂ) :
    domainStolzCone Ω M ζ ⊆ Ω := fun _ hz ↦ hz.1

theorem domainStolzCone_mono {Ω : Set ℂ} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (ζ : ℂ) :
    domainStolzCone Ω M₁ ζ ⊆ domainStolzCone Ω M₂ ζ :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans_le (mul_le_mul_of_nonneg_right hM infDist_nonneg)⟩

/-- $f$ has nontangential limit $L$ at $\zeta$ from $\Omega$ if $f(z) \to L$ inside
`domainStolzCone Ω M ζ` for every aperture $M > 1$. -/
@[expose] def HasNontangentialLimitAt (Ω : Set ℂ) (f : ℂ → ℂ) (ζ L : ℂ) : Prop :=
  ∀ M > 1, Tendsto f (nhdsWithin ζ (domainStolzCone Ω M ζ)) (𝓝 L)

@[grind =]
theorem hasNontangentialLimitAt_iff (Ω : Set ℂ) (f : ℂ → ℂ) (ζ L : ℂ) :
    HasNontangentialLimitAt Ω f ζ L ↔
      ∀ M > 1, Tendsto f (nhdsWithin ζ (domainStolzCone Ω M ζ)) (𝓝 L) := Iff.rfl

variable {ζ L L₁ L₂ : ℂ}

theorem hasNontangentialLimitAt_of_continuous (hf : Continuous f) :
    HasNontangentialLimitAt Ω f ζ (f ζ) :=
  fun _ _ ↦ hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem hasNontangentialLimitAt_const (Ω : Set ℂ) (ζ c : ℂ) :
    HasNontangentialLimitAt Ω (fun _ ↦ c) ζ c :=
  hasNontangentialLimitAt_of_continuous continuous_const

theorem HasNontangentialLimitAt.congr_of_eqOn (hf : HasNontangentialLimitAt Ω f ζ L)
    (hfg : EqOn f g Ω) : HasNontangentialLimitAt Ω g ζ L :=
  fun M hM ↦ (hf M hM).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact hfg hz.1)

theorem HasNontangentialLimitAt.add (hf : HasNontangentialLimitAt Ω f ζ L₁)
    (hg : HasNontangentialLimitAt Ω g ζ L₂) :
    HasNontangentialLimitAt Ω (fun z ↦ f z + g z) ζ (L₁ + L₂) :=
  fun M hM ↦ (hf M hM).add (hg M hM)

theorem HasNontangentialLimitAt.mul (hf : HasNontangentialLimitAt Ω f ζ L₁)
    (hg : HasNontangentialLimitAt Ω g ζ L₂) :
    HasNontangentialLimitAt Ω (fun z ↦ f z * g z) ζ (L₁ * L₂) :=
  fun M hM ↦ (hf M hM).mul (hg M hM)

theorem HasNontangentialLimitAt.smul (c : ℂ) (hf : HasNontangentialLimitAt Ω f ζ L) :
    HasNontangentialLimitAt Ω (fun z ↦ c • f z) ζ (c • L) :=
  (hasNontangentialLimitAt_const Ω ζ c).mul hf

theorem HasNontangentialLimitAt.pow (hf : HasNontangentialLimitAt Ω f ζ L) (n : ℕ) :
    HasNontangentialLimitAt Ω (f ^ n) ζ (L ^ n) := fun M hM ↦ (hf M hM).pow n

theorem HasNontangentialLimitAt.unique {M : ℝ} (hM : 1 < M)
    [hne : (nhdsWithin ζ (domainStolzCone Ω M ζ)).NeBot]
    (h₁ : HasNontangentialLimitAt Ω f ζ L₁) (h₂ : HasNontangentialLimitAt Ω f ζ L₂) :
    L₁ = L₂ := tendsto_nhds_unique (h₁ M hM) (h₂ M hM)

theorem HasNontangentialLimitAt.norm_le {C M : ℝ} (hM : 1 < M)
    [hne : (nhdsWithin ζ (domainStolzCone Ω M ζ)).NeBot]
    (hf : HasNontangentialLimitAt Ω f ζ L) (hC : ∀ z ∈ Ω, ‖f z‖ ≤ C) : ‖L‖ ≤ C :=
  le_of_tendsto (hf M hM).norm (by filter_upwards [self_mem_nhdsWithin] with z hz; exact hC z hz.1)

/-- $f$ agrees with its nontangential boundary trace on $\Gamma$ if $f(z) \to f(\zeta)$
nontangentially for arc-length almost every $\zeta$. -/
@[expose] def HasBoundaryTrace (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ᵐ ζ ∂(arcLengthMeasure γ a b), HasNontangentialLimitAt Ω f ζ (f ζ)

@[grind =]
theorem hasBoundaryTrace_iff (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) :
    HasBoundaryTrace Ω γ a b f ↔
      ∀ᵐ ζ ∂(arcLengthMeasure γ a b), HasNontangentialLimitAt Ω f ζ (f ζ) := Iff.rfl

theorem hasBoundaryTrace_of_continuous {γ : ℝ → ℂ} {a b : ℝ} (hf : Continuous f) :
    HasBoundaryTrace Ω γ a b f :=
  Eventually.of_forall fun _ ↦ hasNontangentialLimitAt_of_continuous hf

theorem hasBoundaryTrace_const (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (c : ℂ) :
    HasBoundaryTrace Ω γ a b (fun _ ↦ c) := hasBoundaryTrace_of_continuous continuous_const

theorem HasBoundaryTrace.add {γ : ℝ → ℂ} {a b : ℝ}
    (hf : HasBoundaryTrace Ω γ a b f) (hg : HasBoundaryTrace Ω γ a b g) :
    HasBoundaryTrace Ω γ a b (fun z ↦ f z + g z) := (hf.and hg).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2

theorem HasBoundaryTrace.mul {γ : ℝ → ℂ} {a b : ℝ}
    (hf : HasBoundaryTrace Ω γ a b f) (hg : HasBoundaryTrace Ω γ a b g) :
    HasBoundaryTrace Ω γ a b (fun z ↦ f z * g z) := (hf.and hg).mono fun _ ⟨h1, h2⟩ ↦ h1.mul h2

theorem HasBoundaryTrace.smul {γ : ℝ → ℂ} {a b : ℝ} (c : ℂ)
    (hf : HasBoundaryTrace Ω γ a b f) : HasBoundaryTrace Ω γ a b (fun z ↦ c • f z) :=
  hf.mono fun _ h ↦ h.smul c

theorem HasBoundaryTrace.pow {γ : ℝ → ℂ} {a b : ℝ}
    (hf : HasBoundaryTrace Ω γ a b f) (n : ℕ) :
    HasBoundaryTrace Ω γ a b (fun z ↦ f z ^ n) := hf.mono fun _ h ↦ h.pow n

/-- Radial boundary value $g^*(e^{i\theta}) = \lim_{r \to 1^-} g(r e^{i\theta})$. -/
@[expose] noncomputable def unitDiscRadialLimit (g : ℂ → ℂ) (θ : ℝ) : ℂ :=
  limUnder (nhdsWithin (1 : ℝ) (Iio 1)) (fun r : ℝ ↦ g (scaledCircleCurve r θ))

theorem unitDiscRadialLimit_def (g : ℂ → ℂ) (θ : ℝ) :
    unitDiscRadialLimit g θ =
      limUnder (nhdsWithin (1 : ℝ) (Iio 1)) (fun r : ℝ ↦ g (scaledCircleCurve r θ)) := rfl

theorem unitDiscRadialLimit_eq_of_tendsto {g : ℂ → ℂ} {θ : ℝ} {L : ℂ}
    (h : Tendsto (fun r : ℝ ↦ g (scaledCircleCurve r θ)) (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 L)) :
    unitDiscRadialLimit g θ = L := h.limUnder_eq

@[simp]
theorem unitDiscRadialLimit_const (c : ℂ) (θ : ℝ) : unitDiscRadialLimit (fun _ ↦ c) θ = c :=
  unitDiscRadialLimit_eq_of_tendsto tendsto_const_nhds

/-- Poisson kernel $P(w, e^{i\theta}) = (1 - \|w\|^2) / \|e^{i\theta} - w\|^2$ on $\mathbb{D}$,
defined via Mathlib's `poissonKernel`. -/
noncomputable abbrev poissonKernel (w : ℂ) (θ : ℝ) : ℝ :=
  _root_.poissonKernel 0 w (Complex.exp (θ * Complex.I))

theorem poissonKernel_def (w : ℂ) (θ : ℝ) :
    poissonKernel w θ = (1 - ‖w‖ ^ 2) / ‖Complex.exp (θ * Complex.I) - w‖ ^ 2 := by
  simp [_root_.poissonKernel_def, Complex.norm_exp_ofReal_mul_I]

theorem poissonKernel_nonneg {w : ℂ} (hw : w ∈ unitDisc) (θ : ℝ) : 0 ≤ poissonKernel w θ := by
  rw [poissonKernel_def]
  exact div_nonneg (by nlinarith [mem_unitDisc_iff.mp hw, norm_nonneg w]) (sq_nonneg _)

/-- Poisson defect $\log \|g(w)\| - \frac{1}{2\pi} \int_0^{2\pi} P(w, e^{i\theta})
\log \|g^*(e^{i\theta})\|\,d\theta$. -/
@[expose] noncomputable def poissonDefect (g : ℂ → ℂ) (w : ℂ) : ℝ :=
  Real.log ‖g w‖ - (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ * Real.log ‖unitDiscRadialLimit g θ‖

theorem poissonDefect_def (g : ℂ → ℂ) (w : ℂ) :
    poissonDefect g w = Real.log ‖g w‖ - (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ * Real.log ‖unitDiscRadialLimit g θ‖ := rfl

theorem poissonDefect_eq_zero_iff (g : ℂ → ℂ) (w : ℂ) :
    poissonDefect g w = 0 ↔ Real.log ‖g w‖ = (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ * Real.log ‖unitDiscRadialLimit g θ‖ :=
  sub_eq_zero

@[simp]
theorem poissonDefect_const_one (w : ℂ) : poissonDefect (fun _ ↦ 1) w = 0 := by
  simp [poissonDefect_def]

/-- A holomorphic nonvanishing function $g$ on $\mathbb{D}$ is an outer function if it has a.e.
nonzero radial boundary values with $\log \|g^*\| \in L^1([0, 2\pi])$ and `poissonDefect g w = 0`
on $\mathbb{D}$. -/
@[expose] def IsOuterFunction (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g unitDisc ∧ (∀ w ∈ unitDisc, g w ≠ 0) ∧
  (∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
    Tendsto (fun r : ℝ ↦ g (scaledCircleCurve r θ))
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (unitDiscRadialLimit g θ))) ∧
  (∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))), unitDiscRadialLimit g θ ≠ 0) ∧
  IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit g θ‖) volume 0 (2 * Real.pi) ∧
  ∀ w ∈ unitDisc, poissonDefect g w = 0

@[grind =]
theorem isOuterFunction_iff (g : ℂ → ℂ) :
    IsOuterFunction g ↔
      DifferentiableOn ℂ g unitDisc ∧ (∀ w ∈ unitDisc, g w ≠ 0) ∧
      (∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
        Tendsto (fun r : ℝ ↦ g (scaledCircleCurve r θ))
          (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (unitDiscRadialLimit g θ))) ∧
      (∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))), unitDiscRadialLimit g θ ≠ 0) ∧
      IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit g θ‖) volume 0 (2 * Real.pi) ∧
      ∀ w ∈ unitDisc, poissonDefect g w = 0 := Iff.rfl

theorem IsOuterFunction.differentiableOn {g : ℂ → ℂ} (hg : IsOuterFunction g) :
    DifferentiableOn ℂ g unitDisc := hg.1

theorem IsOuterFunction.ne_zero {g : ℂ → ℂ} (hg : IsOuterFunction g) {w : ℂ} (hw : w ∈ unitDisc) :
    g w ≠ 0 := hg.2.1 w hw

theorem IsOuterFunction.ae_unitDiscRadialLimit_ne_zero {g : ℂ → ℂ} (hg : IsOuterFunction g) :
    ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))), unitDiscRadialLimit g θ ≠ 0 := hg.2.2.2.1

theorem IsOuterFunction.log_norm_eq {g : ℂ → ℂ} (hg : IsOuterFunction g) {w : ℂ}
    (hw : w ∈ unitDisc) :
    Real.log ‖g w‖ = (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ * Real.log ‖unitDiscRadialLimit g θ‖ :=
  (poissonDefect_eq_zero_iff g w).mp (hg.2.2.2.2.2 w hw)

/-- Carathéodory–Riemann conformal Jordan parametrization $\varphi : \overline{\mathbb{D}} \to
\overline{\Omega}$ intertwining $\gamma$ on $[a, b]$ with `unitCircleCurve` via an
orientation-preserving homeomorphism $\tau : [a, b] \to [0, 2\pi]$. -/
@[expose] def IsConformalJordanParametrization (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (φ : ℂ → ℂ) : Prop
:=
  IsRectifiableJordanCurve γ a b ∧ Ω = boundedComponent (γ '' Icc a b) ∧
  DifferentiableOn ℂ φ unitDisc ∧ InjOn φ (closedBall (0 : ℂ) 1) ∧ φ '' unitDisc = Ω ∧
  ContinuousOn φ (closedBall (0 : ℂ) 1) ∧ (∀ w ∈ unitDisc, deriv φ w ≠ 0) ∧
  ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc a b) ∧ StrictMonoOn τ (Icc a b) ∧
    τ a = 0 ∧ τ b = 2 * Real.pi ∧ ∀ t ∈ Icc a b, φ (unitCircleCurve (τ t)) = γ t

theorem isConformalJordanParametrization_iff (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (φ : ℂ → ℂ) :
    IsConformalJordanParametrization Ω γ a b φ ↔
      IsRectifiableJordanCurve γ a b ∧ Ω = boundedComponent (γ '' Icc a b) ∧
      DifferentiableOn ℂ φ unitDisc ∧ InjOn φ (closedBall (0 : ℂ) 1) ∧ φ '' unitDisc = Ω ∧
      ContinuousOn φ (closedBall (0 : ℂ) 1) ∧ (∀ w ∈ unitDisc, deriv φ w ≠ 0) ∧
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc a b) ∧ StrictMonoOn τ (Icc a b) ∧
        τ a = 0 ∧ τ b = 2 * Real.pi ∧ ∀ t ∈ Icc a b, φ (unitCircleCurve (τ t)) = γ t := Iff.rfl

variable {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}

theorem IsConformalJordanParametrization.isRectifiableJordanCurve
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : IsRectifiableJordanCurve γ a b := hφ.1

theorem IsConformalJordanParametrization.eq_boundedComponent
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : Ω = boundedComponent (γ '' Icc a b) :=
  hφ.2.1

theorem IsConformalJordanParametrization.differentiableOn
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : DifferentiableOn ℂ φ unitDisc := hφ.2.2.1

theorem IsConformalJordanParametrization.injOn_closedBall
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : InjOn φ (closedBall (0 : ℂ) 1) :=
  hφ.2.2.2.1

theorem IsConformalJordanParametrization.injOn
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : InjOn φ unitDisc :=
  hφ.2.2.2.1.mono fun _ hw ↦ mem_closedBall_zero_iff.mpr (mem_unitDisc_iff.mp hw).le

theorem IsConformalJordanParametrization.image_eq
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : φ '' unitDisc = Ω := hφ.2.2.2.2.1

theorem IsConformalJordanParametrization.bijOn
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : BijOn φ unitDisc Ω :=
  ⟨fun _ hw ↦ hφ.image_eq ▸ ⟨_, hw, rfl⟩, hφ.injOn, hφ.image_eq.symm.subset⟩

theorem IsConformalJordanParametrization.continuousOn_closedBall
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : ContinuousOn φ (closedBall (0 : ℂ) 1) :=
  hφ.2.2.2.2.2.1

theorem IsConformalJordanParametrization.deriv_ne_zero
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {w : ℂ} (hw : w ∈ unitDisc) :
    deriv φ w ≠ 0 := hφ.2.2.2.2.2.2.1 w hw

theorem IsConformalJordanParametrization.nonempty
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : Ω.Nonempty :=
  ⟨φ 0, hφ.image_eq ▸ ⟨0, zero_mem_unitDisc, rfl⟩⟩

theorem IsConformalJordanParametrization.mapsTo_sphere
    (hφ : IsConformalJordanParametrization Ω γ a b φ) :
    MapsTo φ (sphere (0 : ℂ) 1) (γ '' Icc a b) := by
  intro w hw
  rw [← image_unitCircleCurve_Icc] at hw
  rcases hw with ⟨θ, hθ, rfl⟩
  obtain ⟨τ, hτ_cont, -, hτa, hτb, hτ_eq⟩ := hφ.2.2.2.2.2.2.2
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hφ.1.le hτ_cont (by rwa [hτa, hτb])
  exact ⟨t, ht, (hτ_eq t ht).symm⟩

theorem IsConformalJordanParametrization.frontier_eq
    (hφ : IsConformalJordanParametrization Ω γ a b φ) : frontier Ω = γ '' Icc a b := by
  rw [hφ.eq_boundedComponent]
  exact hφ.isRectifiableJordanCurve.isJordanCurveParam.frontier_boundedComponent

/-- A positively oriented rectifiable Jordan domain admits a Carathéodory–Riemann conformal
parametrization and has a nontrivial aperture-$2$ Stolz cone at arc-length a.e. boundary point. -/
@[expose] def IsPositivelyOrientedJordanDomain (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  (∃ φ : ℂ → ℂ, IsConformalJordanParametrization Ω γ a b φ) ∧
  (∀ᵐ ζ ∂(arcLengthMeasure γ a b), (nhdsWithin ζ (domainStolzCone Ω 2 ζ)).NeBot)

theorem isPositivelyOrientedJordanDomain_iff (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    IsPositivelyOrientedJordanDomain Ω γ a b ↔
      (∃ φ : ℂ → ℂ, IsConformalJordanParametrization Ω γ a b φ) ∧
      (∀ᵐ ζ ∂(arcLengthMeasure γ a b), (nhdsWithin ζ (domainStolzCone Ω 2 ζ)).NeBot) := Iff.rfl

theorem IsPositivelyOrientedJordanDomain.isRectifiableJordanCurve
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) : IsRectifiableJordanCurve γ a b :=
  hΩ.1.elim fun _ hφ ↦ hφ.isRectifiableJordanCurve

theorem IsPositivelyOrientedJordanDomain.eq_boundedComponent
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) : Ω = boundedComponent (γ '' Icc a b) :=
  hΩ.1.elim fun _ hφ ↦ hφ.eq_boundedComponent

theorem IsPositivelyOrientedJordanDomain.nonempty
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) : Ω.Nonempty :=
  hΩ.1.elim fun _ hφ ↦ hφ.nonempty

theorem IsPositivelyOrientedJordanDomain.frontier_eq
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) : frontier Ω = γ '' Icc a b :=
  hΩ.1.elim fun _ hφ ↦ hφ.frontier_eq

theorem IsPositivelyOrientedJordanDomain.pathLength_pos
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) : 0 < pathLength γ a b :=
  hΩ.isRectifiableJordanCurve.pathLength_pos

theorem IsPositivelyOrientedJordanDomain.ae_norm_le_hInftyNorm
    (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b) (hf : MemHInfty Ω f)
    (hnt : HasBoundaryTrace Ω γ a b f) :
    ∀ᵐ ζ ∂(arcLengthMeasure γ a b), ‖f ζ‖ ≤ hInftyNorm Ω f := by
  filter_upwards [hΩ.2, hnt] with ζ hne hlim
  exact @HasNontangentialLimitAt.norm_le Ω f ζ (f ζ) (hInftyNorm Ω f) 2 one_lt_two hne hlim
    fun _ hz ↦ norm_le_hInftyNorm hf hz

/-- For $f \in H^\infty(\Omega)$ with measurable a.e. nontangential boundary trace on a positively
oriented Jordan domain, $\|f\|_{L^\infty(\Gamma, s)} \le \|f\|_{H^\infty(\Omega)}$. -/
theorem eLpNorm_top_le_hInftyNorm (hΩ : IsPositivelyOrientedJordanDomain Ω γ a b)
    (hf : MemHInfty Ω f) (hnt : HasBoundaryTrace Ω γ a b f)
    (hmeas : AEStronglyMeasurable f (arcLengthMeasure γ a b)) :
    (eLpNorm f ⊤ (arcLengthMeasure γ a b)).toReal ≤ hInftyNorm Ω f := by
  have hel : eLpNorm f ⊤ (arcLengthMeasure γ a b) ≤ ENNReal.ofReal (hInftyNorm Ω f) := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound (hΩ.ae_norm_le_hInftyNorm hf hnt)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel).trans
    (ENNReal.toReal_ofReal (hInftyNorm_nonneg Ω f)).le

/-- Classical Smirnov class $E^1(\Omega)$ (Duren, Sec. 10.1): $f$ is holomorphic on $\Omega$ and
admits a conformal Jordan parametrization $\varphi : \mathbb{D} \to \Omega$ with uniformly bounded
level-curve $L^1$ norms $\int_0^{2\pi} \|(\varphi(r e^{it}))'\| \|f(\varphi(r e^{it}))\|\,dt$ for
$r \in (0, 1)$. -/
@[expose] def MemSmirnovClass (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧
  ∃ φ : ℂ → ℂ, IsConformalJordanParametrization Ω γ a b φ ∧
    ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (conformalLevelCurve φ r) t‖ * ‖f (conformalLevelCurve φ r t)‖ ≤ C

theorem memSmirnovClass_iff (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) :
    MemSmirnovClass Ω γ a b f ↔
      DifferentiableOn ℂ f Ω ∧
      ∃ φ : ℂ → ℂ, IsConformalJordanParametrization Ω γ a b φ ∧
        ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖deriv (conformalLevelCurve φ r) t‖ * ‖f (conformalLevelCurve φ r t)‖ ≤ C := Iff.rfl

theorem MemSmirnovClass.differentiableOn (hf : MemSmirnovClass Ω γ a b f) :
    DifferentiableOn ℂ f Ω := hf.1

/-- A positively oriented rectifiable Jordan domain is a Smirnov domain if it admits a conformal
Jordan parametrization $\varphi$ whose derivative $\varphi'$ is an outer function on
$\mathbb{D}$. -/
@[expose] def IsSmirnovDomain (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  IsPositivelyOrientedJordanDomain Ω γ a b ∧
  ∃ φ : ℂ → ℂ, IsConformalJordanParametrization Ω γ a b φ ∧ IsOuterFunction (deriv φ)

theorem isSmirnovDomain_iff (Ω : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    IsSmirnovDomain Ω γ a b ↔
      IsPositivelyOrientedJordanDomain Ω γ a b ∧
      ∃ φ : ℂ → ℂ, IsConformalJordanParametrization Ω γ a b φ ∧ IsOuterFunction (deriv φ) :=
  Iff.rfl

theorem IsSmirnovDomain.isPositivelyOrientedJordanDomain (hΩ : IsSmirnovDomain Ω γ a b) :
    IsPositivelyOrientedJordanDomain Ω γ a b := hΩ.1

theorem IsSmirnovDomain.exists_conformal_outer_deriv (hΩ : IsSmirnovDomain Ω γ a b) :
    ∃ φ : ℂ → ℂ, IsConformalJordanParametrization Ω γ a b φ ∧ IsOuterFunction (deriv φ) := hΩ.2

end BoundedAnalyticAndBoundary

/-! ### 3. Unit-disc witnesses and non-tautology counterexamples -/

section Witnesses

private theorem toReal_eVariationOn_unitCircleCurve_le {u v : ℝ} (huv : u ≤ v) :
    (eVariationOn unitCircleCurve (Icc u v)).toReal ≤ v - u := by
  have hle : eVariationOn unitCircleCurve (Icc u v) ≤ ENNReal.ofReal (v - u) := by
    simpa only [ENNReal.coe_one, one_mul, Function.comp_id, eVariationOn_id_Icc] using
      (lipschitzWith_unitCircleCurve.lipschitzOnWith (s := Icc u v)).comp_eVariationOn_le
        (mapsTo_id (Icc u v))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
    (ENNReal.toReal_ofReal (sub_nonneg.mpr huv)).le

/-- Chord-arc bound for `unitCircleCurve` with sharp constant $\pi / 2$. -/
theorem isLavrentievCurve_unitCircleCurve :
    IsLavrentievCurve unitCircleCurve 0 (2 * Real.pi) := by
  refine ⟨isRectifiableJordanCurve_unitCircleCurve, Real.pi / 2, by positivity, ?_⟩
  intro s hs t ht
  set u : ℝ := min s t
  set v : ℝ := max s t
  have hu0 : 0 ≤ u := le_min hs.1 ht.1
  have huv : u ≤ v := min_le_max
  have hv2 : v ≤ 2 * Real.pi := max_le hs.2 ht.2
  have hbv := isRectifiableJordanCurve_unitCircleCurve.boundedVariationOn
  have h1 : arcLengthBetween unitCircleCurve s t ≤ v - u :=
    toReal_eVariationOn_unitCircleCurve_le huv
  have h2 : pathLength unitCircleCurve 0 (2 * Real.pi) - arcLengthBetween unitCircleCurve s t ≤
      2 * Real.pi - (v - u) := by
    have hfin : ∀ x y, 0 ≤ x → y ≤ 2 * Real.pi → eVariationOn unitCircleCurve (Icc x y) ≠ ⊤ :=
      fun _ _ hx hy ↦ ne_top_of_le_ne_top hbv (eVariationOn.mono _ (Icc_subset_Icc hx hy))
    have hu1 : eVariationOn unitCircleCurve (Icc 0 v) =
        eVariationOn unitCircleCurve (Icc 0 u) + eVariationOn unitCircleCurve (Icc u v) := by
      rw [← Icc_union_Icc_eq_Icc hu0 huv]
      exact eVariationOn.union unitCircleCurve (isGreatest_Icc hu0) (isLeast_Icc huv)
    have hu2 : eVariationOn unitCircleCurve (Icc 0 (2 * Real.pi)) =
        eVariationOn unitCircleCurve (Icc 0 v) +
          eVariationOn unitCircleCurve (Icc v (2 * Real.pi)) := by
      rw [← Icc_union_Icc_eq_Icc (hu0.trans huv) hv2]
      exact eVariationOn.union unitCircleCurve (isGreatest_Icc (hu0.trans huv)) (isLeast_Icc hv2)
    have hsplit : pathLength unitCircleCurve 0 (2 * Real.pi) -
        arcLengthBetween unitCircleCurve s t = (eVariationOn unitCircleCurve (Icc 0 u)).toReal +
          (eVariationOn unitCircleCurve (Icc v (2 * Real.pi))).toReal := by
      rw [pathLength_def, arcLengthBetween_def, hu2,
        ENNReal.toReal_add (hfin 0 v le_rfl hv2) (hfin v (2 * Real.pi) (hu0.trans huv) le_rfl),
        hu1, ENNReal.toReal_add (hfin 0 u le_rfl (huv.trans hv2)) (hfin u v hu0 hv2)]
      ring
    linarith [hsplit, toReal_eVariationOn_unitCircleCurve_le hu0,
      toReal_eVariationOn_unitCircleCurve_le hv2]
  set θ : ℝ := min (v - u) (2 * Real.pi - (v - u))
  have hθ0 : 0 ≤ θ := le_min (sub_nonneg.mpr huv) (by linarith)
  have hθpi : θ ≤ Real.pi := by
    linarith [min_le_left (v - u) (2 * Real.pi - (v - u)),
      min_le_right (v - u) (2 * Real.pi - (v - u))]
  have hchord : ‖unitCircleCurve s - unitCircleCurve t‖ = 2 * |Real.sin ((v - u) / 2)| := by
    have hfac : unitCircleCurve s - unitCircleCurve t =
        unitCircleCurve t * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
      simp only [unitCircleCurve_apply, mul_sub, mul_one, ← Complex.exp_add]
      congr 1; push_cast; ring_nf
    rw [hfac, norm_mul, norm_unitCircleCurve, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    rcases le_total s t with hle | hle
    · rw [show v - u = t - s by dsimp only [u, v]; rw [max_eq_right hle, min_eq_left hle],
        show (s - t) / 2 = -((t - s) / 2) by ring, Real.sin_neg, abs_neg]
    · rw [show v - u = s - t by dsimp only [u, v]; rw [max_eq_left hle, min_eq_right hle]]
  have hsin_eq : Real.sin ((v - u) / 2) = Real.sin (θ / 2) := by
    dsimp only [θ]
    rcases le_total (v - u) (2 * Real.pi - (v - u)) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, show (2 * Real.pi - (v - u)) / 2 = Real.pi - (v - u) / 2 by ring,
        Real.sin_pi_sub]
  have hjordan := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
  have hsin_ge : θ / Real.pi ≤ |Real.sin ((v - u) / 2)| := by
    rw [hsin_eq, show 2 / Real.pi * (θ / 2) = θ / Real.pi by field_simp [Real.pi_ne_zero]] at *
    exact hjordan.trans (le_abs_self _)
  refine (min_le_min h1 h2).trans ?_
  rw [hchord]; linarith [(div_le_iff₀ Real.pi_pos).mp hsin_ge]

/-- The identity map is a conformal Jordan parametrization of the open unit disc. -/
theorem isConformalJordanParametrization_unitCircleCurve_id :
    IsConformalJordanParametrization unitDisc unitCircleCurve 0 (2 * Real.pi) id :=
  ⟨isRectifiableJordanCurve_unitCircleCurve, boundedComponent_unitCircleCurve.symm,
   differentiableOn_id, injOn_id _, image_id _, continuousOn_id, fun _ _ ↦ by simp,
   id, continuousOn_id, strictMonoOn_id, rfl, rfl, fun _ _ ↦ rfl⟩

/-- The constant function $1$ is an outer function on $\mathbb{D}$. -/
theorem isOuterFunction_const_one : IsOuterFunction (fun _ ↦ (1 : ℂ)) :=
  ⟨differentiableOn_const 1, fun _ _ ↦ one_ne_zero,
   Eventually.of_forall fun _ ↦ by rw [unitDiscRadialLimit_const]; exact tendsto_const_nhds,
   Eventually.of_forall fun _ ↦ by rw [unitDiscRadialLimit_const]; exact one_ne_zero,
   by simp, fun _ _ ↦ by simp⟩

private theorem nhdsWithin_domainStolzCone_unitDisc_neBot {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (nhdsWithin ζ (domainStolzCone unitDisc 2 ζ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 ζ) := by
    simpa only [Complex.ofReal_one, one_mul] using
      (((Complex.continuous_ofReal.tendsto 1).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
  refine mem_closure_of_tendsto htend
    (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ?_)
  have hnorm : ‖(r : ℂ) * ζ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hζ, mul_one]
  have hsub : ‖(r : ℂ) * ζ - ζ‖ = 1 - r := by
    rw [show (r : ℂ) * ζ - ζ = ((r - 1 : ℝ) : ℂ) * ζ by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hr.2]), neg_sub, hζ, mul_one]
  have hinf : 1 - r ≤ infDist ((r : ℂ) * ζ) unitDiscᶜ := (le_infDist ⟨1, by simp⟩).mpr fun w hw ↦ by
    have hw1 : 1 ≤ ‖w‖ := by simpa only [mem_compl_iff, mem_unitDisc_iff, not_lt] using hw
    rw [dist_comm, dist_eq_norm]; linarith [norm_sub_norm_le w ((r : ℂ) * ζ)]
  exact ⟨mem_unitDisc_iff.mpr (by rw [hnorm]; exact hr.2), by linarith [hsub, hinf, hr.2]⟩

/-- The unit disc bounded by `unitCircleCurve` is a positively oriented rectifiable Jordan domain.
-/
theorem isPositivelyOrientedJordanDomain_unitCircleCurve :
    IsPositivelyOrientedJordanDomain unitDisc unitCircleCurve 0 (2 * Real.pi) := by
  refine ⟨⟨id, isConformalJordanParametrization_unitCircleCurve_id⟩, ?_⟩
  filter_upwards [ae_mem_image_arcLengthMeasure isRectifiablePath_unitCircleCurve] with ζ hζ
  rw [image_unitCircleCurve_Icc, mem_sphere_zero_iff_norm] at hζ
  exact nhdsWithin_domainStolzCone_unitDisc_neBot hζ

/-- Witness under standard Lean axioms: the open unit disc bounded by `unitCircleCurve` is a
Smirnov domain. -/
theorem isSmirnovDomain_unitCircleCurve :
    IsSmirnovDomain unitDisc unitCircleCurve 0 (2 * Real.pi) := by
  refine ⟨isPositivelyOrientedJordanDomain_unitCircleCurve,
    id, isConformalJordanParametrization_unitCircleCurve_id, ?_⟩
  rw [show deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) by ext z; simp]
  exact isOuterFunction_const_one

/-- Witness under standard Lean axioms: every constant function lies in the Smirnov class
$E^1(\mathbb{D})$. -/
theorem memSmirnovClass_unitDisc_const (c : ℂ) :
    MemSmirnovClass unitDisc unitCircleCurve 0 (2 * Real.pi) (fun _ ↦ c) := by
  refine ⟨differentiableOn_const c, id, isConformalJordanParametrization_unitCircleCurve_id,
    2 * Real.pi * ‖c‖, fun r hr ↦ ?_⟩
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      ‖deriv (conformalLevelCurve id r) t‖ * ‖c‖ = r * ‖c‖ := fun t _ ↦ by
    rw [conformalLevelCurve_id, deriv_scaledCircleCurve, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  have hmul : r * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg c)
  nlinarith [Real.two_pi_pos]

/-- Witness under standard Lean axioms: `unitCircleCurve` has winding number $1$ around
$0 \in \mathbb{D}$. -/
theorem windingNumber_unitCircleCurve_zero :
    contourIntegral unitCircleCurve 0 (2 * Real.pi) (fun z ↦ (z - 0)⁻¹) =
      2 * Real.pi * Complex.I := by
  rw [contourIntegral_eq_intervalIntegral_of_lipschitzOnWith Real.two_pi_pos.le
    (lipschitzWith_unitCircleCurve.lipschitzOnWith (s := Icc 0 (2 * Real.pi)))]
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      (deriv unitCircleCurve t) • (unitCircleCurve t - 0)⁻¹ = Complex.I := fun t _ ↦ by
    rw [deriv_unitCircleCurve, smul_eq_mul, sub_zero, mul_assoc, unitCircleCurve_apply,
      mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul]
  push_cast; ring

/-- Non-tautology witness: the zero function is not an outer function. -/
theorem not_isOuterFunction_zero : ¬ IsOuterFunction (fun _ ↦ (0 : ℂ)) :=
  fun h ↦ h.ne_zero zero_mem_unitDisc rfl

/-- Non-tautology witness: $z \mapsto (1 - z)^{-1}$ does not belong to $H^\infty(\mathbb{D})$. -/
theorem not_memHInfty_inv_one_sub_unitDisc : ¬ MemHInfty unitDisc (fun z ↦ (1 - z)⁻¹) := by
  rintro ⟨-, M, hM⟩
  set r : ℝ := 1 - (max M 1 + 1)⁻¹
  have hle_inv : (max M 1 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right M 1])
  have hz_mem : (r : ℂ) ∈ unitDisc := by
    rw [mem_unitDisc_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [show (0 : ℝ) < (max M 1 + 1)⁻¹ by positivity]
  have hle : ‖(1 - (r : ℂ))⁻¹‖ ≤ M := hM ⟨(r : ℂ), hz_mem, rfl⟩
  rw [show 1 - (r : ℂ) = (((max M 1 + 1)⁻¹ : ℝ) : ℂ) by simp only [r]; push_cast; ring,
    ← Complex.ofReal_inv, inv_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
  linarith [le_max_left M 1]

end Witnesses

end PaperLib.SmirnovDomains

end
