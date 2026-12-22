/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HessianBochnerIdentities

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Riemannian Bernis-Type Inequality and Hessian Comparison Inequality

Establishes the Riemannian Bernis-type inequality, the intermediate Hessian-gradient integral
estimate, and the functional comparison inequality between
$\int_M |\mathrm{Hess}\,\sqrt{u}|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$ and
$\int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$ for strictly positive smooth
functions on compact boundaryless Riemannian manifolds:

1. **Square-root and quadratic Bernis-type inequalities**:
   $\left(\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g\right)^{1/2} \le
   (\sqrt{n} + 2) \left(\int_M u |\mathrm{Hess}\,\log
   u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g\right)^{1/2}$
   and $\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g \le
   (\sqrt{n} + 2)^2 \int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$.
2. **Intermediate Hessian-gradient integral bound**:
   $\int_M \frac{\mathrm{Hess}\,u(\nabla u, \nabla u)}{u^2}\,\mathrm{dVol}_g \le
   (\sqrt{n} + 2)(\sqrt{n} + 1)\int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$.
3. **Hessian comparison inequality**:
   $\int_M |\mathrm{Hess}\,\sqrt{u}|_{\mathrm{HS}}^2\,\mathrm{dVol}_g \le
   \left(\frac{1}{4} + \frac{(\sqrt{n} + 2)(\sqrt{n} + 1)}{4}\right)
   \int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$.

## Main declarations

* `RiemannianGeometry.sqrt_integral_norm_mgradient_pow_four_div_cube_le`: sharp Cauchy–Schwarz root
  bound $\left(\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g\right)^{1/2} \le
  (\sqrt{n} + 2) \left(\int_M u |\mathrm{Hess}\,\log
  u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g\right)^{1/2}$.
* `RiemannianGeometry.bernis_inequality_le`, `RiemannianGeometry.bernis_inequality`:
  Riemannian Bernis-type inequality with explicit dimension-dependent constant $(\sqrt{n} + 2)^2$
  and existential positive constant $C > 0$.
* `RiemannianGeometry.integral_hessian_mgradient_div_sq_le`:
  intermediate Hessian-gradient integral bound with constant $(\sqrt{n} + 2)(\sqrt{n} + 1)$.
* `RiemannianGeometry.hessian_sqrt_le_mul_hessian_log_le`,
  `RiemannianGeometry.hessian_sqrt_le_mul_hessian_log`:
  Riemannian Hessian comparison inequality with explicit dimension-dependent constant
  $\frac{1}{4} + \frac{(\sqrt{n} + 2)(\sqrt{n} + 1)}{4}$ and existential positive constant $C > 0$.

## References

* Tomasz Cieślak, Michał Gaczkowski, Wojciech Kryński, *A functional inequality between Hessians
  in spaces with non-zero curvature*, arXiv:2506.07292 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace RiemannianGeometry

private lemma abs_integral_mul_le_sqrt_mul_sqrt {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {f g : M → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg
  have hnn : 0 ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by positivity
  have hsq : (∫ x, f x * g x ∂μ) ^ 2 ≤ (√(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hcs
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnn] at hsqrt

section ContinuityHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma continuous_sqrt_mul_laplace_log {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    Continuous (fun x ↦ √(u x) * laplaceBeltrami I (fun y ↦ Real.log (u y)) x) :=
  hu.continuous.sqrt.mul (contMDiff_laplaceBeltrami_smooth I
    (contMDiff_log_of_pos I hu hpos)).continuous

private lemma continuous_sqrt_mul_norm_sq_log {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    Continuous (fun x ↦ √(u x) * ‖mgradient I (fun y ↦ Real.log (u y)) x‖ ^ 2) :=
  hu.continuous.sqrt.mul (contMDiff_norm_sq_mgradient_smooth I
    (contMDiff_log_of_pos I hu hpos)).continuous

private lemma continuous_sqrt_mul_hessianSqNorm_log {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    Continuous (fun x ↦ √(u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x)) :=
  (hu.continuous.mul (continuous_hessianSqNorm I
    ((contMDiff_log_of_pos I hu hpos).of_le (by simp)))).sqrt

end ContinuityHelpers

section CompactEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instContRiemCompact :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

private lemma integrable_mul_hessianSqNorm_log {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    Integrable (fun x ↦ u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x)
      (riemannianVolume I M) := by
  have hw := contMDiff_log_of_pos I hu hpos
  exact integrable_continuous_compact I
    (hu.continuous.mul (continuous_hessianSqNorm I (hw.of_le (by simp))))

private lemma integral_sqrt_mul_norm_sq_log_sq {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, (√(u x) * ‖mgradient I (fun y ↦ Real.log (u y)) x‖ ^ 2) ^ 2
        ∂riemannianVolume I M =
      ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_pow, Real.sq_sqrt (hpos x).le,
    norm_sq_mgradient_log_of_pos I (hu.mdifferentiable (by simp) x) (hpos x)]
  field_simp [(hpos x).ne']

private lemma integral_sqrt_mul_hessianSqNorm_log_sq {u : M → ℝ} (hpos : ∀ x, 0 < u x) :
    ∫ x, (√(u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x)) ^ 2 ∂riemannianVolume I M =
      ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  exact Real.sq_sqrt (mul_nonneg (hpos x).le (hessianSqNorm_nonneg I _ x))

private lemma abs_integral_mul_laplace_log_mul_norm_sq_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    |∫ x, u x * laplaceBeltrami I (fun y ↦ Real.log (u y)) x *
        ‖mgradient I (fun y ↦ Real.log (u y)) x‖ ^ 2 ∂riemannianVolume I M| ≤
      √(Module.finrank ℝ E : ℝ) *
        √(∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M) *
        √(∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M) := by
  let w : M → ℝ := fun y ↦ Real.log (u y)
  let φ : M → ℝ := fun x ↦ √(u x) * laplaceBeltrami I w x
  let ψ : M → ℝ := fun x ↦ √(u x) * ‖mgradient I w x‖ ^ 2
  have hφ_cont : Continuous φ := continuous_sqrt_mul_laplace_log I hu hpos
  have hψ_cont : Continuous ψ := continuous_sqrt_mul_norm_sq_log I hu hpos
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt
    (memLp_two_continuous_compact I hφ_cont) (memLp_two_continuous_compact I hψ_cont)
  have hprod : (fun x ↦ u x * laplaceBeltrami I w x * ‖mgradient I w x‖ ^ 2) =
      fun x ↦ φ x * ψ x := by
    ext x
    dsimp only [φ, ψ]
    calc
      u x * laplaceBeltrami I w x * ‖mgradient I w x‖ ^ 2
          = (√(u x) * √(u x)) * laplaceBeltrami I w x * ‖mgradient I w x‖ ^ 2 := by
            rw [Real.mul_self_sqrt (hpos x).le]
      _ = (√(u x) * laplaceBeltrami I w x) * (√(u x) * ‖mgradient I w x‖ ^ 2) := by ring
  have hle_pt : ∀ x, φ x ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * (u x * hessianSqNorm I w x) := by
    intro x
    dsimp only [φ]
    rw [mul_pow, Real.sq_sqrt (hpos x).le]
    have htr := laplaceBeltrami_sq_le_finrank_mul_hessianSqNorm I w x
    nlinarith [(hpos x).le]
  have hφ_sq_int : ∫ x, φ x ^ 2 ∂riemannianVolume I M ≤
      (Module.finrank ℝ E : ℝ) * ∫ x, u x * hessianSqNorm I w x ∂riemannianVolume I M := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_continuous_compact I (hφ_cont.pow 2))
      ((integrable_mul_hessianSqNorm_log I hu hpos).const_mul _) hle_pt
  have hroot : √(∫ x, φ x ^ 2 ∂riemannianVolume I M) ≤
      √(Module.finrank ℝ E : ℝ) *
        √(∫ x, u x * hessianSqNorm I w x ∂riemannianVolume I M) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hφ_sq_int
  rw [hprod]
  rw [integral_sqrt_mul_norm_sq_log_sq I hu hpos] at hcs
  calc
    |∫ x, φ x * ψ x ∂riemannianVolume I M|
        ≤ √(∫ x, φ x ^ 2 ∂riemannianVolume I M) *
          √(∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M) := hcs
    _ ≤ (√(Module.finrank ℝ E : ℝ) *
          √(∫ x, u x * hessianSqNorm I w x ∂riemannianVolume I M)) *
          √(∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M) :=
        mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)

private lemma abs_integral_mul_hessian_log_mgradient_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    |∫ x, u x * hessian I (fun y ↦ Real.log (u y)) x
        (mgradient I (fun y ↦ Real.log (u y)) x) (mgradient I (fun y ↦ Real.log (u y)) x)
        ∂riemannianVolume I M| ≤
      √(∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M) *
        √(∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M) := by
  let w : M → ℝ := fun y ↦ Real.log (u y)
  have hw := contMDiff_log_of_pos I hu hpos
  let χ : M → ℝ := fun x ↦ √(u x * hessianSqNorm I w x)
  let ψ : M → ℝ := fun x ↦ √(u x) * ‖mgradient I w x‖ ^ 2
  have hχ_cont : Continuous χ := continuous_sqrt_mul_hessianSqNorm_log I hu hpos
  have hψ_cont : Continuous ψ := continuous_sqrt_mul_norm_sq_log I hu hpos
  have hpt_le : ∀ x, |u x * hessian I w x (mgradient I w x) (mgradient I w x)| ≤ χ x * ψ x := by
    intro x
    have hinf := infinityLaplacian_sq_le_hessianSqNorm_mul_norm_pow_four I w x
    rw [infinityLaplacian_def] at hinf
    have hχψ_sq : (χ x * ψ x) ^ 2 =
        u x * hessianSqNorm I w x * (u x * (‖mgradient I w x‖ ^ 2) ^ 2) := by
      dsimp only [χ, ψ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (hpos x).le (hessianSqNorm_nonneg I w x)),
        Real.sq_sqrt (hpos x).le]
    have hsq : |u x * hessian I w x (mgradient I w x) (mgradient I w x)| ^ 2 ≤ (χ x * ψ x) ^ 2 := by
      rw [sq_abs, hχψ_sq]
      calc
        (u x * hessian I w x (mgradient I w x) (mgradient I w x)) ^ 2
            = u x ^ 2 * hessian I w x (mgradient I w x) (mgradient I w x) ^ 2 := by ring
        _ ≤ u x ^ 2 * (hessianSqNorm I w x * ‖mgradient I w x‖ ^ 4) :=
            mul_le_mul_of_nonneg_left hinf (sq_nonneg _)
        _ = u x * hessianSqNorm I w x * (u x * (‖mgradient I w x‖ ^ 2) ^ 2) := by ring
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  have hint_lhs : Integrable
      (fun x ↦ |u x * hessian I w x (mgradient I w x) (mgradient I w x)|)
      (riemannianVolume I M) :=
    integrable_continuous_compact I
      ((hu.continuous.mul (continuous_hessian_mgradient_self I hw)).abs)
  have hint_rhs : Integrable (fun x ↦ χ x * ψ x) (riemannianVolume I M) :=
    integrable_continuous_compact I (hχ_cont.mul hψ_cont)
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt
    (memLp_two_continuous_compact I hχ_cont) (memLp_two_continuous_compact I hψ_cont)
  rw [integral_sqrt_mul_hessianSqNorm_log_sq I hpos,
    integral_sqrt_mul_norm_sq_log_sq I hu hpos] at hcs
  calc
    |∫ x, u x * hessian I w x (mgradient I w x) (mgradient I w x) ∂riemannianVolume I M|
        ≤ ∫ x, |u x * hessian I w x (mgradient I w x) (mgradient I w x)|
          ∂riemannianVolume I M := abs_integral_le_integral_abs
    _ ≤ ∫ x, χ x * ψ x ∂riemannianVolume I M := integral_mono hint_lhs hint_rhs hpt_le
    _ ≤ |∫ x, χ x * ψ x ∂riemannianVolume I M| := le_abs_self _
    _ ≤ √(∫ x, u x * hessianSqNorm I w x ∂riemannianVolume I M) *
        √(∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M) := hcs

end CompactEstimates

section FunctionalInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instContRiemFunc :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- Square-root form of the Riemannian Bernis-type inequality: on a compact boundaryless Riemannian
manifold of dimension $n$, for every smooth positive function $u$,
$\left(\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g\right)^{1/2} \le
(\sqrt{n} + 2)\left(\int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,
\mathrm{dVol}_g\right)^{1/2}$. -/
theorem sqrt_integral_norm_mgradient_pow_four_div_cube_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    √(∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M) ≤
      (√(Module.finrank ℝ E : ℝ) + 2) *
        √(∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M) := by
  let μ := riemannianVolume I M
  let w : M → ℝ := fun y ↦ Real.log (u y)
  let I4 := ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂μ
  let Ilog := ∫ x, u x * hessianSqNorm I w x ∂μ
  have hI4_nn : 0 ≤ I4 :=
    integral_nonneg fun x ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (hpos x).le _)
  rcases (Real.sqrt_nonneg I4).eq_or_lt with h0 | hpos_sqrt
  · rw [← h0]
    positivity
  · have hid := integral_norm_mgradient_pow_four_div_cube_eq I hu hpos
    have h1 := abs_integral_mul_laplace_log_mul_norm_sq_le I hu hpos
    have h2 := abs_integral_mul_hessian_log_mgradient_le I hu hpos
    have hbound : I4 ≤ (√(Module.finrank ℝ E : ℝ) + 2) * √Ilog * √I4 := by
      have hneg1 := neg_le_abs (∫ x, u x * laplaceBeltrami I w x * ‖mgradient I w x‖ ^ 2 ∂μ)
      have hneg2 := neg_le_abs
        (∫ x, u x * hessian I w x (mgradient I w x) (mgradient I w x) ∂μ)
      dsimp only [μ, I4, Ilog, w] at hneg1 hneg2 h1 h2 hid ⊢
      linarith
    have hmul : √I4 * √I4 ≤ ((√(Module.finrank ℝ E : ℝ) + 2) * √Ilog) * √I4 := by
      rw [Real.mul_self_sqrt hI4_nn]
      dsimp only [μ, I4, Ilog, w] at hbound ⊢
      linarith
    exact le_of_mul_le_mul_right hmul hpos_sqrt

/-- **Bernis-type inequality (explicit dimension constant)**: on a compact boundaryless Riemannian
manifold of dimension $n$, for every smooth positive function $u$,
$\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g \le
(\sqrt{n} + 2)^2 \int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$. -/
theorem bernis_inequality_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M ≤
      (√(Module.finrank ℝ E : ℝ) + 2) ^ 2 *
        ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M := by
  let μ := riemannianVolume I M
  let w : M → ℝ := fun y ↦ Real.log (u y)
  have hI4_nn : 0 ≤ ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂μ :=
    integral_nonneg fun x ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (hpos x).le _)
  have hIlog_nn : 0 ≤ ∫ x, u x * hessianSqNorm I w x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (hpos x).le (hessianSqNorm_nonneg I w x)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (sqrt_integral_norm_mgradient_pow_four_div_cube_le I hu hpos) 2
  rw [Real.sq_sqrt hI4_nn, mul_pow, Real.sq_sqrt hIlog_nn] at hsq
  exact hsq

/-- **Bernis-type inequality**: on any compact boundaryless Riemannian manifold $(M, g)$, there
exists a positive constant $C$ such that for every smooth positive function $u : M \to \mathbb{R}$,
$\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g \le
C \int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$. -/
theorem bernis_inequality :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M ≤
        C * ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M :=
  ⟨(√(Module.finrank ℝ E : ℝ) + 2) ^ 2, by positivity,
    fun hu hpos ↦ bernis_inequality_le I hu hpos⟩

/-- **Intermediate Hessian-gradient estimate**: on a compact boundaryless Riemannian manifold of
dimension $n$, for every smooth positive function $u$,
$\int_M \frac{\mathrm{Hess}\,u(\nabla u, \nabla u)}{u^2}\,\mathrm{dVol}_g \le
(\sqrt{n} + 2)(\sqrt{n} + 1)\int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$. -/
theorem integral_hessian_mgradient_div_sq_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2 ∂riemannianVolume I M ≤
      (√(Module.finrank ℝ E : ℝ) + 2) * (√(Module.finrank ℝ E : ℝ) + 1) *
        ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M := by
  let μ := riemannianVolume I M
  let w : M → ℝ := fun y ↦ Real.log (u y)
  let I4 := ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂μ
  let Ilog := ∫ x, u x * hessianSqNorm I w x ∂μ
  have hIlog_nn : 0 ≤ Ilog :=
    integral_nonneg fun x ↦ mul_nonneg (hpos x).le (hessianSqNorm_nonneg I w x)
  have hrew : (fun x ↦ laplaceBeltrami I w x * (‖mgradient I u x‖ ^ 2 / u x)) =
      fun x ↦ u x * laplaceBeltrami I w x * ‖mgradient I w x‖ ^ 2 := by
    ext x
    rw [norm_sq_mgradient_log_of_pos I (hu.mdifferentiable (by simp) x) (hpos x)]
    field_simp [(hpos x).ne']
  have habs_cross :
      |∫ x, laplaceBeltrami I w x * (‖mgradient I u x‖ ^ 2 / u x) ∂μ| ≤
        √(Module.finrank ℝ E : ℝ) * √Ilog * √I4 := by
    rw [hrew]
    exact abs_integral_mul_laplace_log_mul_norm_sq_le I hu hpos
  have hroot_le := sqrt_integral_norm_mgradient_pow_four_div_cube_le I hu hpos
  have hcross_le :
      |∫ x, laplaceBeltrami I w x * (‖mgradient I u x‖ ^ 2 / u x) ∂μ| ≤
        √(Module.finrank ℝ E : ℝ) * (√(Module.finrank ℝ E : ℝ) + 2) * Ilog := by
    calc
      |∫ x, laplaceBeltrami I w x * (‖mgradient I u x‖ ^ 2 / u x) ∂μ|
          ≤ √(Module.finrank ℝ E : ℝ) * √Ilog * √I4 := habs_cross
      _ ≤ √(Module.finrank ℝ E : ℝ) * √Ilog *
          ((√(Module.finrank ℝ E : ℝ) + 2) * √Ilog) :=
          mul_le_mul_of_nonneg_left hroot_le (by positivity)
      _ = √(Module.finrank ℝ E : ℝ) * (√(Module.finrank ℝ E : ℝ) + 2) * (√Ilog * √Ilog) := by
          ring
      _ = √(Module.finrank ℝ E : ℝ) * (√(Module.finrank ℝ E : ℝ) + 2) * Ilog := by
          rw [Real.mul_self_sqrt hIlog_nn]
  have hid := integral_hessian_mgradient_div_sq_eq I hu hpos
  have hbernis := bernis_inequality_le I hu hpos
  have hneg := neg_le_abs (∫ x, laplaceBeltrami I w x * (‖mgradient I u x‖ ^ 2 / u x) ∂μ)
  dsimp only [μ, I4, Ilog, w] at hid hbernis hcross_le hneg ⊢
  linarith

/-- **Hessian comparison inequality (explicit dimension constant)**: on a compact boundaryless
Riemannian manifold of dimension $n$, for every smooth positive function $u$,
$\int_M |\mathrm{Hess}\,\sqrt{u}|_{\mathrm{HS}}^2\,\mathrm{dVol}_g \le
\left(\frac{1}{4} + \frac{(\sqrt{n} + 2)(\sqrt{n} + 1)}{4}\right)
\int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$. -/
theorem hessian_sqrt_le_mul_hessian_log_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M ≤
      (1 / 4 + (√(Module.finrank ℝ E : ℝ) + 2) * (√(Module.finrank ℝ E : ℝ) + 1) / 4) *
        ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M := by
  have hcomp := integral_hessianSqNorm_sqrt_eq_comparison I hu hpos
  have hest := integral_hessian_mgradient_div_sq_le I hu hpos
  have hI4_nn : 0 ≤ ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M :=
    integral_nonneg fun x ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (hpos x).le _)
  linarith

/-- **Riemannian Hessian comparison inequality**: on any compact boundaryless Riemannian manifold
$(M, g)$, there exists a positive constant $C$ such that for any smooth positive function
$u : M \to \mathbb{R}$,
$\int_M |\mathrm{Hess}\,\sqrt{u}|_{\mathrm{HS}}^2\,\mathrm{dVol}_g \le
C \int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g$. -/
theorem hessian_sqrt_le_mul_hessian_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M ≤
        C * ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M :=
  ⟨1 / 4 + (√(Module.finrank ℝ E : ℝ) + 2) * (√(Module.finrank ℝ E : ℝ) + 1) / 4,
    by positivity, fun hu hpos ↦ hessian_sqrt_le_mul_hessian_log_le I hu hpos⟩

end FunctionalInequality

end RiemannianGeometry
