/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.BoundaryVariation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Green.Jordan
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Topology.JordanCurve.Interval

/-!
# Planar Regular Simple Closed Curves, Gauss--Green Bridge, and Perimeter Curvature Variations

This module develops planar curve shape calculus on `EuclideanSpace ℝ (Fin 2)` on top of
`PaperLib.Analysis.CalculusOfVariations.BoundaryVariation`:

1. **Planar regular simple closed curves**: `PaperLib.Calculus.IsRegularSimpleClosedCurve`, the
   winding-based orientation sign `PaperLib.Calculus.curveOrientationSign`, the
   orientation-independent outward unit normal `PaperLib.Calculus.curveOutwardNormal`, and the
   scalar curvature `PaperLib.Calculus.curveMeanCurvature`, together with Jordan curve, finite
   positive arclength, measurability, and $L^2(\mathcal{H}^1_{\mathrm{E}})$ integrability
   properties.
2. **Planar Gauss--Green bridge**: `PaperLib.Calculus.planarCurveGaussGreenBundle` and
   `PaperLib.Calculus.isGaussGreenBoundaryDomain_of_regularSimpleClosedCurve` proving
   `MeasureTheory.IsGaussGreenBoundaryDomain` for any bounded open domain bounded by a regular
   simple closed curve via Jordan separation and Green's flux theorem.
3. **Boundary-integral and perimeter curvature variations**:
   `PaperLib.Calculus.hasDerivAt_planarBoundaryIntegral_identityPerturb_zero`, the
   tangential-divergence integration-by-parts identity
   `PaperLib.Calculus.integral_tangentialDivergence_eq_integral_curveMeanCurvature`, and the
   perimeter mean-curvature variation
   `PaperLib.Calculus.hasDerivAt_planarPerimeter_identityPerturb_zero`.
4. **Circle benchmarks**: `PaperLib.Calculus.planarCircleCurve` and
   `PaperLib.Calculus.planarClockwiseCircleCurve`, confirming $C^\infty$ regularity, frontier
   coincidence with `Metric.sphere`, outward normal $R^{-1}(x - x_0)$, and positive constant
   curvature $R^{-1} > 0$ in both orientations.

## Main definitions

* `PaperLib.Calculus.IsRegularSimpleClosedCurve`, `PaperLib.Calculus.curveOrientationSign`,
  `PaperLib.Calculus.curveParamUnitTangent`, `PaperLib.Calculus.curveParamOutwardNormal`,
  `PaperLib.Calculus.curveOutwardNormal`, `PaperLib.Calculus.curveParamMeanCurvature`,
  `PaperLib.Calculus.curveMeanCurvature`, `PaperLib.Calculus.planarCurveGaussGreenBundle`,
  `PaperLib.Calculus.planarCircleCurve`, `PaperLib.Calculus.planarClockwiseCircleCurve`.

## Main results

* `PaperLib.Calculus.isGaussGreenBoundaryDomain_of_regularSimpleClosedCurve`,
  `PaperLib.Calculus.volumeReal_pos_of_regularSimpleClosedCurve`.
* `PaperLib.Calculus.hasDerivAt_planarBoundaryIntegral_identityPerturb_zero`,
  `PaperLib.Calculus.integral_tangentialDivergence_eq_integral_curveMeanCurvature`,
  `PaperLib.Calculus.hasDerivAt_planarPerimeter_identityPerturb_zero`.
* `PaperLib.Calculus.isRegularSimpleClosedCurve_planarCircleCurve`,
  `PaperLib.Calculus.isRegularSimpleClosedCurve_planarClockwiseCircleCurve`,
  `PaperLib.Calculus.frontier_ball_eq_image_planarCircleCurve`,
  `PaperLib.Calculus.curveOutwardNormal_planarCircleCurve`,
  `PaperLib.Calculus.curveMeanCurvature_planarCircleCurve`,
  `PaperLib.Calculus.curveOutwardNormal_planarClockwiseCircleCurve`,
  `PaperLib.Calculus.curveMeanCurvature_planarClockwiseCircleCurve`.

## References

* L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems* (2000), Oxford University Press.
* M. C. Delfour and J.-P. Zolésio, *Structure of shape derivatives for nonsmooth domains* (1992),
  Journal of Functional Analysis 104(1), 1--33.
* E. Giusti, *Minimal Surfaces and Functions of Bounded Variation* (1984), Birkhäuser.
* Shafeequdheen P, Jyotiranjan Nayak, Vijayakrishna Rowthu, *Shape Gradient Based Non-Parametric
  Mumford-Shah Segmentation Without Level Sets*, arXiv:2505.01791 (2025) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Bornology Calculus Filter Function MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace PaperLib.Calculus

section PlanarCurves

/-- A planar $C^1$ curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ is a regular simple closed curve of
period $L > 0$ if it is $L$-periodic, $C^1$, injective on $[0, L)$, and has $\gamma'(s) \ne 0$. -/
def IsRegularSimpleClosedCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) : Prop :=
  0 < L ∧ Periodic γ L ∧ ContDiff ℝ 1 γ ∧ InjOn γ (Ico 0 L) ∧ ∀ s : ℝ, deriv γ s ≠ 0

/-- Definitional unfolding of `PaperLib.Calculus.IsRegularSimpleClosedCurve`. -/
theorem isRegularSimpleClosedCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    IsRegularSimpleClosedCurve γ L =
      (0 < L ∧ Periodic γ L ∧ ContDiff ℝ 1 γ ∧ InjOn γ (Ico 0 L) ∧ ∀ s : ℝ, deriv γ s ≠ 0) := by
  rfl

/-- Logical characterization of `PaperLib.Calculus.IsRegularSimpleClosedCurve`. -/
@[grind =] theorem isRegularSimpleClosedCurve_iff
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} :
    IsRegularSimpleClosedCurve γ L ↔
      0 < L ∧ Periodic γ L ∧ ContDiff ℝ 1 γ ∧ InjOn γ (Ico 0 L) ∧ ∀ s : ℝ, deriv γ s ≠ 0 := by
  rfl

/-- Strict positivity $0 < L$ of the period of a regular simple closed curve. -/
theorem IsRegularSimpleClosedCurve.period_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsRegularSimpleClosedCurve γ L) : 0 < L := h.1

/-- Periodicity $\gamma(s + L) = \gamma(s)$ of a regular simple closed curve. -/
theorem IsRegularSimpleClosedCurve.periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsRegularSimpleClosedCurve γ L) : Periodic γ L := h.2.1

/-- $C^1$ smoothness of a regular simple closed curve. -/
theorem IsRegularSimpleClosedCurve.contDiff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsRegularSimpleClosedCurve γ L) : ContDiff ℝ 1 γ := h.2.2.1

/-- Global continuity of a regular simple closed curve. -/
theorem IsRegularSimpleClosedCurve.continuous {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsRegularSimpleClosedCurve γ L) : Continuous γ := h.contDiff.continuous

/-- Injectivity of a regular simple closed curve on $[0, L)$. -/
theorem IsRegularSimpleClosedCurve.injOn_Ico {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsRegularSimpleClosedCurve γ L) : InjOn γ (Ico 0 L) := h.2.2.2.1

/-- Nonvanishing velocity $\gamma'(s) \ne 0$ everywhere along a regular simple closed curve. -/
theorem IsRegularSimpleClosedCurve.deriv_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : IsRegularSimpleClosedCurve γ L) (s : ℝ) : deriv γ s ≠ 0 := h.2.2.2.2 s

/-- Orientation sign $\sigma(\gamma, L) \in \{1, -1, 0\}$ via `TauCeti.Contour.jordanSign`. -/
def curveOrientationSign (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) : ℤ :=
  TauCeti.Contour.jordanSign (fun s ↦ Complex.orthonormalBasisOneI.repr.symm (γ s)) 0 L

/-- Definitional formula for `PaperLib.Calculus.curveOrientationSign`. -/
theorem curveOrientationSign_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    curveOrientationSign γ L =
      TauCeti.Contour.jordanSign (fun s ↦ Complex.orthonormalBasisOneI.repr.symm (γ s)) 0 L := by
  rfl

/-- Parametric unit tangent vector $\tau(s) = \|\gamma'(s)\|^{-1}\gamma'(s)$. -/
def curveParamUnitTangent (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ‖deriv γ s‖⁻¹ • deriv γ s

/-- Function-level formula for `PaperLib.Calculus.curveParamUnitTangent`. -/
theorem curveParamUnitTangent_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveParamUnitTangent γ = fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s := by rfl

/-- Pointwise evaluation of `PaperLib.Calculus.curveParamUnitTangent`. -/
@[simp, grind =] theorem curveParamUnitTangent_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    curveParamUnitTangent γ s = ‖deriv γ s‖⁻¹ • deriv γ s := by rfl

/-- Parametric outward unit normal
$\nu(s) = \sigma(\gamma, L)\,\mathrm{curl}_{2\mathrm{D}}(\tau(s))$. -/
def curveParamOutwardNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (curveOrientationSign γ L : ℝ) • EuclideanSpace.curl2Dₗᵢ (curveParamUnitTangent γ s)

/-- Function-level formula for `PaperLib.Calculus.curveParamOutwardNormal`. -/
theorem curveParamOutwardNormal_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    curveParamOutwardNormal γ L = fun s ↦
      (curveOrientationSign γ L : ℝ) • EuclideanSpace.curl2Dₗᵢ (curveParamUnitTangent γ s) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Calculus.curveParamOutwardNormal`. -/
@[simp, grind =] theorem curveParamOutwardNormal_apply
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s : ℝ) :
    curveParamOutwardNormal γ L s =
      (curveOrientationSign γ L : ℝ) • EuclideanSpace.curl2Dₗᵢ (curveParamUnitTangent γ s) := by
  rfl

/-- Spatial outward unit normal vector field on $\mathbb{R}^2$ supported on $\gamma([0, L))$. -/
def curveOutwardNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  have := Classical.propDecidable (x ∈ γ '' Ico 0 L)
  if x ∈ γ '' Ico 0 L then curveParamOutwardNormal γ L (invFunOn γ (Ico 0 L) x) else 0

/-- Spatial outward normal formula in terms of `invFunOn`. -/
theorem curveOutwardNormal_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    curveOutwardNormal γ L x =
      have := Classical.propDecidable (x ∈ γ '' Ico 0 L)
      if x ∈ γ '' Ico 0 L then curveParamOutwardNormal γ L (invFunOn γ (Ico 0 L) x) else 0 := by
  rfl

/-- Parametric scalar mean curvature
$H(s) = -\langle \gamma''(s), \nu(s) \rangle / \|\gamma'(s)\|^2$. -/
def curveParamMeanCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s : ℝ) : ℝ :=
  -⟪deriv (deriv γ) s, curveParamOutwardNormal γ L s⟫_ℝ / ‖deriv γ s‖ ^ 2

/-- Function-level formula for `PaperLib.Calculus.curveParamMeanCurvature`. -/
theorem curveParamMeanCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    curveParamMeanCurvature γ L =
      fun s ↦ -⟪deriv (deriv γ) s, curveParamOutwardNormal γ L s⟫_ℝ / ‖deriv γ s‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `PaperLib.Calculus.curveParamMeanCurvature`. -/
@[simp, grind =] theorem curveParamMeanCurvature_apply
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L s : ℝ) :
    curveParamMeanCurvature γ L s =
      -⟪deriv (deriv γ) s, curveParamOutwardNormal γ L s⟫_ℝ / ‖deriv γ s‖ ^ 2 := by
  rfl

/-- Spatial scalar mean curvature field on $\mathbb{R}^2$ supported on $\gamma([0, L))$. -/
def curveMeanCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  have := Classical.propDecidable (x ∈ γ '' Ico 0 L)
  if x ∈ γ '' Ico 0 L then curveParamMeanCurvature γ L (invFunOn γ (Ico 0 L) x) else 0

/-- Spatial mean curvature formula in terms of `invFunOn`. -/
theorem curveMeanCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    curveMeanCurvature γ L x =
      have := Classical.propDecidable (x ∈ γ '' Ico 0 L)
      if x ∈ γ '' Ico 0 L then curveParamMeanCurvature γ L (invFunOn γ (Ico 0 L) x) else 0 := by
  rfl

private lemma periodic_deriv_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : ℝ} (hf : Periodic f L) : Periodic (deriv f) L := fun s ↦ by
  have hshift : deriv (fun u ↦ f (u + L)) s = deriv f (s + L) := deriv_comp_add_const f L s
  rw [funext hf] at hshift; exact hshift.symm

private lemma exists_mem_Ico_zsmul {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∃ k : ℤ, s - k • L ∈ Ico 0 L :=
  ⟨⌊s / L⌋, by simp only [zsmul_eq_mul]; linarith [(le_div_iff₀ hL).mp (Int.floor_le (s / L))],
    by simp only [zsmul_eq_mul]; linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (s / L))]⟩

private lemma absolutelyContinuousOnInterval_comp_toComplex
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hL : 0 < L) (hγ : ContDiff ℝ 1 γ) :
    AbsolutelyContinuousOnInterval
      (fun s ↦ Complex.orthonormalBasisOneI.repr.symm (γ s)) 0 L := by
  let γℂ : ℝ → ℂ := fun s ↦ Complex.orthonormalBasisOneI.repr.symm (γ s)
  have hγℂ : ContDiff ℝ 1 γℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.comp hγ
  obtain ⟨C, hC⟩ :=
    isCompact_uIcc.exists_bound_of_continuousOn (hγℂ.continuous_deriv le_rfl).continuousOn
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K γℂ (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    refine (convex_Icc 0 L).lipschitzOnWith_of_nnNorm_deriv_le
      (fun s _ ↦ hγℂ.differentiable one_ne_zero s) fun s hs ↦ ?_
    change (‖deriv γℂ s‖₊ : ℝ) ≤ (K : ℝ)
    exact (hC s (uIcc_of_le hL.le ▸ hs)).trans (le_max_left _ _)
  exact hlip.absolutelyContinuousOnInterval

/-- For a regular simple closed curve, $\gamma([0, L)) = \gamma([0, L])$. -/
theorem IsRegularSimpleClosedCurve.image_Ico_eq_image_Icc
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) :
    γ '' Ico 0 L = γ '' Icc 0 L := by
  rcases hγ with ⟨hL, hper, -, -, -⟩
  refine Subset.antisymm (image_mono Ico_subset_Icc_self) ?_
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · exact ⟨0, ⟨le_rfl, hL⟩, by simpa using (hper 0).symm⟩
  · exact ⟨s, ⟨hs.1, hlt⟩, rfl⟩

/-- The trace $\gamma([0, L])$ of a regular simple closed curve is a Jordan curve. -/
theorem IsRegularSimpleClosedCurve.isJordanCurve_image_Icc
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) :
    TauCeti.IsJordanCurve (γ '' Icc 0 L) := by
  rcases hγ with ⟨hL, hper, hcd, hinj, -⟩
  exact TauCeti.isJordanCurve_image_Icc hL hcd.continuous.continuousOn
    (by simpa using (hper 0).symm) hinj

/-- The orientation sign of a regular simple closed curve belongs to $\{1, -1\}$. -/
theorem IsRegularSimpleClosedCurve.curveOrientationSign_eq_one_or_neg_one
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) :
    curveOrientationSign γ L = 1 ∨ curveOrientationSign γ L = -1 := by
  rcases hγ with ⟨hL, hper, hcd, hinj, -⟩; rw [curveOrientationSign_def]
  exact (absolutelyContinuousOnInterval_comp_toComplex hL hcd).jordanSign_eq_one_or_neg_one hL
    (by congr 1; simpa using (hper 0).symm)
    (Complex.orthonormalBasisOneI.repr.symm.injective.comp_injOn hinj)

private lemma integral_image_curve_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (g : EuclideanSpace ℝ (Fin 2) → F) :
    (∫ x in γ '' Icc 0 L, g x ∂μHE[1]) = ∫ s in (0 : ℝ)..L, ‖deriv γ s‖ • g (γ s) := by
  have himg := hγ.image_Ico_eq_image_Icc; rcases hγ with ⟨hL, -, hcd, hinj, hderiv_ne⟩
  have hfderiv_inj : ∀ s ∈ Ico 0 L, Injective (fderiv ℝ γ s) := by
    intro s _ u v huv; rw [← toSpanSingleton_deriv] at huv
    exact smul_left_injective ℝ (hderiv_ne s) (by simpa using huv)
  have harea := TauCeti.integral_image_eq_integral_normDet_fderiv_smul measurableSet_Ico
    (fun s _ ↦ hcd.differentiable one_ne_zero s) hfderiv_inj hinj g
  rw [Module.finrank_self ℝ] at harea
  rw [← himg, harea, intervalIntegral.integral_of_le hL.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ico fun s _ ↦ ?_
  rw [LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe, fderiv_apply_one_eq_deriv]

/-- The $1$-dimensional Hausdorff measure of a regular simple closed curve is finite. -/
theorem IsRegularSimpleClosedCurve.measure_image_Icc_lt_top
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) :
    μHE[1] (γ '' Icc 0 L) < ⊤ := by
  rw [← hγ.image_Ico_eq_image_Icc]; rcases hγ with ⟨-, -, hcd, hinj, hderiv_ne⟩
  have hfderiv_inj : ∀ s ∈ Ico 0 L, Injective (fderiv ℝ γ s) := by
    intro s _ u v huv; rw [← toSpanSingleton_deriv] at huv
    exact smul_left_injective ℝ (hderiv_ne s) (by simpa using huv)
  have hlint := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul measurableSet_Ico
    (fun s _ ↦ hcd.differentiable one_ne_zero s) hfderiv_inj hinj
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ≥0∞))
  rw [Module.finrank_self ℝ] at hlint
  have h1 : μHE[1] (γ '' Ico 0 L) = ∫⁻ _ in γ '' Ico 0 L, (1 : ℝ≥0∞) ∂μHE[1] := by simp
  rw [h1, hlint]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
    (hcd.continuous_deriv le_rfl).norm.continuousOn
  calc ∫⁻ s in Ico 0 L, ENNReal.ofReal (fderiv ℝ γ s).toLinearMap.normDet * 1
      ≤ ∫⁻ _ in Ico 0 L, ENNReal.ofReal C := by
        refine setLIntegral_mono' measurableSet_Ico fun s hs ↦ ?_
        rw [mul_one, LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe,
          fderiv_apply_one_eq_deriv]
        exact ENNReal.ofReal_le_ofReal (by simpa using hC s (Ico_subset_Icc_self hs))
    _ = ENNReal.ofReal C * volume (Ico 0 L) := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ico])

/-- The real $1$-dimensional Hausdorff arclength of $\gamma([0, L])$ equals
$\int_0^L \|\gamma'(s)\|\,\mathrm{d}s$. -/
theorem IsRegularSimpleClosedCurve.measureReal_image_Icc_eq_intervalIntegral
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) :
    (μHE[1]).real (γ '' Icc 0 L) = ∫ s in (0 : ℝ)..L, ‖deriv γ s‖ := by
  simpa using integral_image_curve_eq_intervalIntegral hγ (fun _ ↦ (1 : ℝ))

/-- Every regular simple closed curve has strictly positive $1$-dimensional Hausdorff length. -/
theorem IsRegularSimpleClosedCurve.measureReal_image_Icc_pos
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) :
    0 < (μHE[1]).real (γ '' Icc 0 L) := by
  rw [hγ.measureReal_image_Icc_eq_intervalIntegral]; rcases hγ with ⟨hL, -, hcd, -, hderiv_ne⟩
  exact intervalIntegral.integral_pos hL (hcd.continuous_deriv le_rfl).norm.continuousOn
    (fun s _ ↦ norm_nonneg _) ⟨0, left_mem_Icc.mpr hL.le, norm_pos_iff.mpr (hderiv_ne 0)⟩

/-- Along the curve, `PaperLib.Calculus.curveOutwardNormal` evaluates everywhere to
`PaperLib.Calculus.curveParamOutwardNormal`. -/
theorem IsRegularSimpleClosedCurve.curveOutwardNormal_apply_curve
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) (s : ℝ) :
    curveOutwardNormal γ L (γ s) = curveParamOutwardNormal γ L s := by
  rcases hγ with ⟨hL, hper, -, hinj, -⟩
  obtain ⟨k, hk⟩ := exists_mem_Ico_zsmul hL s
  let s₀ := s - k • L
  have hs : s₀ + k • L = s := sub_add_cancel s (k • L)
  have hγ_eq : γ s = γ s₀ := hs ▸ hper.zsmul k s₀
  have hmem : γ s ∈ γ '' Ico 0 L := ⟨s₀, hk, hγ_eq.symm⟩
  have hinv : invFunOn γ (Ico 0 L) (γ s) = s₀ := hγ_eq ▸ hinj.leftInvOn_invFunOn hk
  have hper_d : Periodic (deriv γ) L := periodic_deriv_of_periodic hper
  have hper_ν : Periodic (curveParamOutwardNormal γ L) L := fun u ↦ by
    simp only [curveParamOutwardNormal_apply, curveParamUnitTangent_apply, hper_d u]
  rw [curveOutwardNormal_def]; dsimp only; split_ifs
  rw [hinv]; exact (hs ▸ hper_ν.zsmul k s₀).symm

/-- On $\gamma([0, L])$, `PaperLib.Calculus.curveOutwardNormal` has unit Euclidean norm. -/
theorem IsRegularSimpleClosedCurve.norm_curveOutwardNormal_eq_one
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ γ '' Icc 0 L) :
    ‖curveOutwardNormal γ L x‖ = 1 := by
  obtain ⟨s, -, rfl⟩ := hx
  rw [hγ.curveOutwardNormal_apply_curve, curveParamOutwardNormal_apply, norm_smul,
    Real.norm_eq_abs, LinearIsometryEquiv.norm_map, curveParamUnitTangent_apply, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hγ.2.2.2.2 s))]
  rcases hγ.curveOrientationSign_eq_one_or_neg_one with hσ | hσ <;> simp [hσ]

private lemma measurable_invFunOn_curve
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      have := Classical.propDecidable (x ∈ γ '' Ico 0 L)
      if x ∈ γ '' Ico 0 L then invFunOn γ (Ico 0 L) x else 0) := by
  classical
  let C := γ '' Ico 0 L
  have hC_meas : MeasurableSet C := by
    change MeasurableSet (γ '' Ico 0 L); rw [hγ.image_Ico_eq_image_Icc]
    exact (isCompact_Icc.image hγ.2.2.1.continuous).isClosed.measurableSet
  have he := hγ.2.2.1.continuous.continuousOn.measurableEmbedding measurableSet_Ico hγ.2.2.2.1
  intro B hB
  have hpre : (fun x ↦ if x ∈ C then invFunOn γ (Ico 0 L) x else 0) ⁻¹' B =
      ((Ico 0 L).domRestrict γ '' (((↑) : Ico 0 L → ℝ) ⁻¹' B)) ∪
        (if (0 : ℝ) ∈ B then Cᶜ else ∅) := by
    ext x; by_cases hx : x ∈ C
    · obtain ⟨s, hs, rfl⟩ := hx
      have hmem : γ s ∈ C := ⟨s, hs, rfl⟩
      have hinv : invFunOn γ (Ico 0 L) (γ s) = s := hγ.2.2.2.1.leftInvOn_invFunOn hs
      simp only [hmem, ↓reduceIte, mem_preimage, hinv, mem_union, mem_image, Subtype.exists,
        domRestrict_apply]
      refine ⟨fun hsB ↦ Or.inl ⟨s, hs, hsB, rfl⟩, ?_⟩
      rintro (⟨t, ht, htB, hγt⟩ | h)
      · exact hγ.2.2.2.1 ht hs hγt ▸ htB
      · by_cases h0B : (0 : ℝ) ∈ B <;> simp_all
    · simp only [hx, ↓reduceIte, mem_preimage, mem_union]
      have hnot_img : x ∉ (Ico 0 L).domRestrict γ '' (((↑) : Ico 0 L → ℝ) ⁻¹' B) := by
        rintro ⟨⟨t, ht⟩, -, rfl⟩; exact hx ⟨t, ht, rfl⟩
      by_cases h0B : (0 : ℝ) ∈ B <;> simp [h0B, hx, hnot_img]
  rw [hpre]; refine (he.measurableSet_image.mpr (measurable_subtypeVal hB)).union ?_
  by_cases h0B : (0 : ℝ) ∈ B <;> simp [h0B, hC_meas.compl]

/-- Borel measurability of `PaperLib.Calculus.curveOutwardNormal` for any regular simple closed
curve. -/
theorem IsRegularSimpleClosedCurve.measurable_curveOutwardNormal
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) :
    Measurable (curveOutwardNormal γ L) := by
  classical
  have hC_meas : MeasurableSet (γ '' Ico 0 L) := by
    rw [hγ.image_Ico_eq_image_Icc]
    exact (isCompact_Icc.image hγ.2.2.1.continuous).isClosed.measurableSet
  have hc_d : Continuous (deriv γ) := hγ.2.2.1.continuous_deriv le_rfl
  have hcont_ν : Continuous (curveParamOutwardNormal γ L) := by
    rw [curveParamOutwardNormal_def]
    exact (continuous_const (y := (curveOrientationSign γ L : ℝ))).smul
      (EuclideanSpace.curl2Dₗᵢ.continuous.comp
        ((hc_d.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hγ.2.2.2.2 s)).smul hc_d))
  have heq : curveOutwardNormal γ L = fun x ↦
      if x ∈ γ '' Ico 0 L then curveParamOutwardNormal γ L
        (if x ∈ γ '' Ico 0 L then invFunOn γ (Ico 0 L) x else 0) else 0 := by
    ext x; by_cases hx : x ∈ γ '' Ico 0 L <;> simp [curveOutwardNormal_def, hx]
  rw [heq]
  exact Measurable.ite hC_meas (hcont_ν.measurable.comp (measurable_invFunOn_curve hγ))
    measurable_const

/-- Along the curve, `PaperLib.Calculus.curveMeanCurvature` evaluates everywhere to
`PaperLib.Calculus.curveParamMeanCurvature`. -/
theorem IsRegularSimpleClosedCurve.curveMeanCurvature_apply_curve
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hγ : IsRegularSimpleClosedCurve γ L) (s : ℝ) :
    curveMeanCurvature γ L (γ s) = curveParamMeanCurvature γ L s := by
  rcases hγ with ⟨hL, hper, -, hinj, -⟩
  obtain ⟨k, hk⟩ := exists_mem_Ico_zsmul hL s
  let s₀ := s - k • L
  have hs : s₀ + k • L = s := sub_add_cancel s (k • L)
  have hγ_eq : γ s = γ s₀ := hs ▸ hper.zsmul k s₀
  have hmem : γ s ∈ γ '' Ico 0 L := ⟨s₀, hk, hγ_eq.symm⟩
  have hinv : invFunOn γ (Ico 0 L) (γ s) = s₀ := hγ_eq ▸ hinj.leftInvOn_invFunOn hk
  have hper_d : Periodic (deriv γ) L := periodic_deriv_of_periodic hper
  have hper_dd : Periodic (deriv (deriv γ)) L := periodic_deriv_of_periodic hper_d
  have hper_H : Periodic (curveParamMeanCurvature γ L) L := fun u ↦ by
    simp only [curveParamMeanCurvature_apply, curveParamOutwardNormal_apply,
      curveParamUnitTangent_apply, hper_d u, hper_dd u]
  rw [curveMeanCurvature_def]; dsimp only; split_ifs
  rw [hinv]; exact (hs ▸ hper_H.zsmul k s₀).symm

private lemma continuous_curveParamMeanCurvature
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (hγ2 : ContDiff ℝ 2 γ) :
    Continuous (curveParamMeanCurvature γ L) := by
  rw [curveParamMeanCurvature_def]
  have hc_d : Continuous (deriv γ) := hγ.2.2.1.continuous_deriv le_rfl
  have hc_dd : Continuous (deriv (deriv γ)) :=
    ((contDiff_succ_iff_deriv.mp hγ2).2.2).continuous_deriv le_rfl
  have hc_nu : Continuous (curveParamOutwardNormal γ L) :=
    (continuous_const (y := (curveOrientationSign γ L : ℝ))).smul
      (EuclideanSpace.curl2Dₗᵢ.continuous.comp
        ((hc_d.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hγ.2.2.2.2 s)).smul hc_d))
  exact (hc_dd.inner hc_nu).neg.div (hc_d.norm.pow 2) fun s ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hγ.2.2.2.2 s))

/-- Borel measurability of `PaperLib.Calculus.curveMeanCurvature` for a $C^2$ regular simple closed
curve. -/
theorem IsRegularSimpleClosedCurve.measurable_curveMeanCurvature
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (hγ2 : ContDiff ℝ 2 γ) :
    Measurable (curveMeanCurvature γ L) := by
  classical
  have hC_meas : MeasurableSet (γ '' Ico 0 L) := by
    rw [hγ.image_Ico_eq_image_Icc]
    exact (isCompact_Icc.image hγ.2.2.1.continuous).isClosed.measurableSet
  have heq : curveMeanCurvature γ L = fun x ↦
      if x ∈ γ '' Ico 0 L then curveParamMeanCurvature γ L
        (if x ∈ γ '' Ico 0 L then invFunOn γ (Ico 0 L) x else 0) else 0 := by
    ext x; by_cases hx : x ∈ γ '' Ico 0 L <;> simp [curveMeanCurvature_def, hx]
  rw [heq]
  exact Measurable.ite hC_meas
    ((continuous_curveParamMeanCurvature hγ hγ2).measurable.comp (measurable_invFunOn_curve hγ))
    measurable_const

/-- For a $C^2$ regular simple closed curve, `PaperLib.Calculus.curveMeanCurvature` belongs to
$L^2(\mathcal{H}^1_{\mathrm{E}} \llcorner \gamma([0, L]))$. -/
theorem IsRegularSimpleClosedCurve.memLp_two_curveMeanCurvature
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (hγ2 : ContDiff ℝ 2 γ) :
    MemLp (curveMeanCurvature γ L) 2
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (γ '' Icc 0 L)) := by
  have : IsFiniteMeasure
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (γ '' Icc 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hγ.measure_image_Icc_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
    (continuous_curveParamMeanCurvature hγ hγ2).continuousOn
  refine MemLp.of_bound (hγ.measurable_curveMeanCurvature hγ2).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (isCompact_Icc.image hγ.2.2.1.continuous).isClosed.measurableSet]
    with x ⟨s, hs, hxs⟩
  rw [← hxs, hγ.curveMeanCurvature_apply_curve]; exact hC s hs

/-- For a $C^2$ regular simple closed curve, `PaperLib.Calculus.curveMeanCurvature` is integrable
with respect to $\mathcal{H}^1_{\mathrm{E}}$ on $\gamma([0, L])$. -/
theorem IsRegularSimpleClosedCurve.integrableOn_curveMeanCurvature
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (hγ2 : ContDiff ℝ 2 γ) :
    IntegrableOn (curveMeanCurvature γ L) (γ '' Icc 0 L) μHE[1] := by
  have : IsFiniteMeasure
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (γ '' Icc 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hγ.measure_image_Icc_lt_top⟩
  exact (hγ.memLp_two_curveMeanCurvature hγ2).integrable one_le_two

/-- Canonical Gauss--Green boundary bundle for a bounded planar domain $\Omega \subset \mathbb{R}^2$
whose boundary is traced by $(\gamma, L)$. -/
def planarCurveGaussGreenBundle (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) : MeasureTheory.GaussGreenBundle 2 where
  interiorSet := Ω
  boundarySet := frontier Ω
  interiorMeasure := volume
  boundaryMeasure := (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (frontier Ω)
  outwardNormal := curveOutwardNormal γ L

/-- Explicit constructor formula for `PaperLib.Calculus.planarCurveGaussGreenBundle`. -/
theorem planarCurveGaussGreenBundle_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    planarCurveGaussGreenBundle Ω γ L =
      ⟨Ω, frontier Ω, volume,
        (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (frontier Ω),
        curveOutwardNormal γ L⟩ := by rfl

/-- Interior set of `PaperLib.Calculus.planarCurveGaussGreenBundle`. -/
@[simp, grind =] theorem planarCurveGaussGreenBundle_interiorSet
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    (planarCurveGaussGreenBundle Ω γ L).interiorSet = Ω := by rfl

/-- Boundary set of `PaperLib.Calculus.planarCurveGaussGreenBundle`. -/
@[simp, grind =] theorem planarCurveGaussGreenBundle_boundarySet
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    (planarCurveGaussGreenBundle Ω γ L).boundarySet = frontier Ω := by rfl

/-- Interior measure of `PaperLib.Calculus.planarCurveGaussGreenBundle`. -/
@[simp, grind =] theorem planarCurveGaussGreenBundle_interiorMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    (planarCurveGaussGreenBundle Ω γ L).interiorMeasure = volume := by rfl

/-- Boundary measure of `PaperLib.Calculus.planarCurveGaussGreenBundle`. -/
@[simp, grind =] theorem planarCurveGaussGreenBundle_boundaryMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    (planarCurveGaussGreenBundle Ω γ L).boundaryMeasure =
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (frontier Ω) := by rfl

/-- Outward normal of `PaperLib.Calculus.planarCurveGaussGreenBundle`. -/
@[simp, grind =] theorem planarCurveGaussGreenBundle_outwardNormal
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    (planarCurveGaussGreenBundle Ω γ L).outwardNormal = curveOutwardNormal γ L := by rfl

/-- Any bounded open planar domain whose frontier is a regular simple closed curve is nonempty and
has strictly positive finite real Lebesgue area. -/
theorem volumeReal_pos_of_regularSimpleClosedCurve
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hfr : frontier Ω = γ '' Icc 0 L) : 0 < volume.real Ω := by
  have hne : Ω.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : γ 0 ∈ frontier Ω := hfr ▸ mem_image_of_mem γ ⟨le_rfl, hγ.period_pos.le⟩
    simp [hemp] at h0
  exact ENNReal.toReal_pos (hΩ_open.measure_pos volume hne).ne' hΩ_bdd.measure_lt_top.ne

/-- **Planar Gauss--Green theorem for bounded open domains bounded by a regular simple closed
curve**. -/
theorem isGaussGreenBoundaryDomain_of_regularSimpleClosedCurve
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hfr : frontier Ω = γ '' Icc 0 L) :
    MeasureTheory.IsGaussGreenBoundaryDomain Ω (planarCurveGaussGreenBundle Ω γ L) := by
  let D := planarCurveGaussGreenBundle Ω γ L
  have hfin_bd : IsFiniteMeasure D.boundaryMeasure :=
    ⟨by rw [planarCurveGaussGreenBundle_boundaryMeasure, Measure.restrict_apply_univ, hfr]
        exact hγ.measure_image_Icc_lt_top⟩
  have hcompl : D.boundaryMeasure (frontier Ω)ᶜ = 0 := by
    rw [planarCurveGaussGreenBundle_boundaryMeasure,
      Measure.restrict_apply isClosed_frontier.measurableSet.compl, compl_inter_self, measure_empty]
  have hmeas_ν : Measurable D.outwardNormal := hγ.measurable_curveOutwardNormal
  have hunit_ν : ∀ x ∈ frontier Ω, ‖D.outwardNormal x‖ = 1 :=
    fun x hx ↦ hγ.norm_curveOutwardNormal_eq_one (hfr ▸ hx)
  refine MeasureTheory.isGaussGreenBoundaryDomain_iff.mpr
    ⟨rfl, rfl, rfl, hfin_bd, hcompl, hmeas_ν, hunit_ν, fun F hF ↦ ?_⟩
  have hcont_div : Continuous (MeasureTheory.fderivDivergence F) := by
    rw [MeasureTheory.fderivDivergence_def]; refine continuous_finsetSum _ fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
    exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_div : IntegrableOn (MeasureTheory.fderivDivergence F) Ω volume :=
    (hcont_div.continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hint_flux : IntegrableOn (fun x ↦ ⟪F x, D.outwardNormal x⟫_ℝ)
      (frontier Ω) D.boundaryMeasure := by
    obtain ⟨CF, hCF⟩ := (hfr ▸ isCompact_Icc.image hγ.2.2.1.continuous).exists_bound_of_continuousOn
      hF.continuous.continuousOn
    have hmeas_f : Measurable fun x ↦ ⟪F x, D.outwardNormal x⟫_ℝ :=
      (continuous_inner (𝕜 := ℝ)).measurable.comp (hF.continuous.measurable.prodMk hmeas_ν)
    refine Integrable.mono' (integrable_const CF) hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    calc ‖⟪F x, D.outwardNormal x⟫_ℝ‖ ≤ ‖F x‖ * ‖D.outwardNormal x‖ := norm_inner_le_norm _ _
      _ = ‖F x‖ := by rw [hunit_ν x hx, mul_one]
      _ ≤ CF := hCF x hx
  refine ⟨hint_div, hint_flux, ?_⟩
  let eℂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let γℂ : ℝ → ℂ := fun s ↦ eℂ (γ s)
  have hL : 0 < L := hγ.1
  have hac := absolutelyContinuousOnInterval_comp_toComplex hL hγ.2.2.1
  have hclosed : γℂ 0 = γℂ L := by dsimp only [γℂ]; congr 1; simpa using (hγ.2.1 0).symm
  have hinjℂ : InjOn γℂ (Ico 0 L) := eℂ.injective.comp_injOn hγ.2.2.2.1
  let Ωℂ : Set ℂ := eℂ '' Ω
  have hΩℂ_open : IsOpen Ωℂ := eℂ.toHomeomorph.isOpenMap Ω hΩ_open
  have hΩℂ_bdd : IsBounded Ωℂ := eℂ.lipschitzWith.isBounded_image hΩ_bdd
  have hfr_Ωℂ : frontier Ωℂ = γℂ '' uIcc 0 L := by
    have h1 := (eℂ.toHomeomorph.image_frontier Ω).symm
    change frontier Ωℂ = eℂ '' frontier Ω at h1
    rw [h1, hfr, uIcc_of_le hL.le]; ext z; simp [γℂ]
  have hJC : TauCeti.IsJordanCurve (frontier Ωℂ) := by
    rw [hfr_Ωℂ, uIcc_of_le hL.le]
    exact TauCeti.isJordanCurve_image_Icc hL
      (eℂ.continuous.comp hγ.2.2.1.continuous).continuousOn hclosed hinjℂ
  have hΩℂ_inside : Ωℂ = TauCeti.filledHull (γℂ '' uIcc 0 L) \ (γℂ '' uIcc 0 L) :=
    hfr_Ωℂ ▸ hJC.eq_filledHull_sdiff_of_isOpen_of_isBounded hΩℂ_open hΩℂ_bdd
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let X : ℂ → ℝ := fun z ↦ F (eℂ.symm z) 0; let Y : ℂ → ℝ := fun z ↦ F (eℂ.symm z) 1
  have hX : ContDiffOn ℝ 1 X univ :=
    (p0.contDiff.comp (hF.comp eℂ.symm.toContinuousLinearEquiv.contDiff)).contDiffOn
  have hY : ContDiffOn ℝ 1 Y univ :=
    (p1.contDiff.comp (hF.comp eℂ.symm.toContinuousLinearEquiv.contDiff)).contDiffOn
  have hgreen := (TauCeti.Green.green_ac_flux_jordan hL hac hclosed hinjℂ isOpen_univ
    (subset_univ _) hX hY).2.2
  rw [← hΩℂ_inside] at hgreen
  let me : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    Complex.measurableEquivPi.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      Complex.volume_preserving_equiv_pi
  have hme_eq : ∀ z : ℂ, me z = eℂ.symm z := fun z ↦ by
    ext i; fin_cases i <;> simp [me, eℂ, Complex.orthonormalBasisOneI_repr_apply]
  have hpre_Ωℂ : me ⁻¹' Ω = Ωℂ := by
    ext z; simp only [mem_preimage, hme_eq, Ωℂ, mem_image]
    exact ⟨fun hx ↦ ⟨eℂ.symm z, hx, eℂ.apply_symm_apply z⟩,
      fun ⟨x, hx, hzx⟩ ↦ hzx ▸ (eℂ.symm_apply_apply x).symm ▸ hx⟩
  have hdiv_pt : ∀ z : ℂ,
      fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I =
        MeasureTheory.fderivDivergence F (eℂ.symm z) := fun z ↦ by
    rw [MeasureTheory.fderivDivergence_apply, Fin.sum_univ_two]
    have hd0 : HasFDerivAt X ((fderiv ℝ (p0 ∘ F) (eℂ.symm z)).comp
        eℂ.symm.toContinuousLinearEquiv.toContinuousLinearMap) z :=
      ((p0.contDiff.comp hF).differentiable one_ne_zero (eℂ.symm z)).hasFDerivAt.comp z
        eℂ.symm.toContinuousLinearEquiv.hasFDerivAt
    have hd1 : HasFDerivAt Y ((fderiv ℝ (p1 ∘ F) (eℂ.symm z)).comp
        eℂ.symm.toContinuousLinearEquiv.toContinuousLinearMap) z :=
      ((p1.contDiff.comp hF).differentiable one_ne_zero (eℂ.symm z)).hasFDerivAt.comp z
        eℂ.symm.toContinuousLinearEquiv.hasFDerivAt
    have he0 : eℂ.symm 1 = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp [eℂ, Complex.orthonormalBasisOneI_repr_apply]
    have he1 : eℂ.symm Complex.I = EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [eℂ, Complex.orthonormalBasisOneI_repr_apply]
    rw [hd0.fderiv, hd1.fderiv]; simp [p0, p1, Function.comp_def, he0, he1]
  have hint_vol : (∫ z in Ωℂ, (fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I)) =
      ∫ x in Ω, MeasureTheory.fderivDivergence F x := by
    rw [← hmp.setIntegral_preimage_emb me.measurableEmbedding, hpre_Ωℂ]
    exact setIntegral_congr_fun hΩℂ_open.measurableSet (fun z _ ↦ by rw [hdiv_pt z, hme_eq])
  let σ : ℝ := (curveOrientationSign γ L : ℝ)
  have hσ_sq : σ * σ = 1 := by
    rcases hγ.curveOrientationSign_eq_one_or_neg_one with hσ | hσ <;> simp [σ, hσ]
  have hderiv_γℂ : ∀ s : ℝ, deriv γℂ s = eℂ (deriv γ s) := fun s ↦
    ((eℂ.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s
      (hγ.2.2.1.differentiable one_ne_zero s).hasDerivAt)).deriv
  have hbd_pt : ∀ s : ℝ,
      σ * (X (γℂ s) * (deriv γℂ s).im - Y (γℂ s) * (deriv γℂ s).re) =
        ‖deriv γ s‖ * ⟪F (γ s), curveOutwardNormal γ L (γ s)⟫_ℝ := fun s ↦ by
    have hre : (deriv γℂ s).re = deriv γ s 0 := by
      rw [hderiv_γℂ s]; simp [eℂ, Complex.orthonormalBasisOneI_repr_symm_apply]
    have him : (deriv γℂ s).im = deriv γ s 1 := by
      rw [hderiv_γℂ s]; simp [eℂ, Complex.orthonormalBasisOneI_repr_symm_apply]
    have hn_ne : ‖deriv γ s‖ ≠ 0 := norm_ne_zero_iff.mpr (hγ.2.2.2.2 s)
    simp only [X, Y, γℂ, LinearIsometryEquiv.symm_apply_apply]
    rw [hre, him, hγ.curveOutwardNormal_apply_curve, curveParamOutwardNormal_apply,
      curveParamUnitTangent_apply, inner_smul_right, map_smul, inner_smul_right,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, EuclideanSpace.curl2Dₗᵢ_apply_zero,
      EuclideanSpace.curl2Dₗᵢ_apply_one, σ]; field_simp [hn_ne]; ring
  have hint_bd : (∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) =
      σ * ∫ s in (0 : ℝ)..L, (X (γℂ s) * (deriv γℂ s).im - Y (γℂ s) * (deriv γℂ s).re) := by
    rw [planarCurveGaussGreenBundle_boundaryMeasure,
      Measure.restrict_restrict_of_subset subset_rfl, planarCurveGaussGreenBundle_outwardNormal,
      hfr, integral_image_curve_eq_intervalIntegral hγ, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [smul_eq_mul, hbd_pt s]
  change (∫ x in Ω, MeasureTheory.fderivDivergence F x) =
    ∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure
  rw [hint_bd, hgreen, ← curveOrientationSign_def, hint_vol, ← mul_assoc, hσ_sq, one_mul]

/-! ### Planar boundary-integral and perimeter curvature variations -/

/-- **Planar boundary-integral variation along `Calculus.identityPerturb`**. -/
theorem hasDerivAt_planarBoundaryIntegral_identityPerturb_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (hΩ_bdd : IsBounded Ω) (hfr : frontier Ω = γ '' Icc 0 L)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {V₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hV₀ : ContDiff ℝ 1 V₀) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y in frontier (identityPerturb V₀ t '' Ω), φ y ∂μHE[1])
      (∫ x in frontier Ω,
        (⟪∇ φ x, V₀ x⟫_ℝ +
          φ x * tangentialDivergence (curveOutwardNormal γ L) V₀ x) ∂μHE[1]) 0 := by
  obtain ⟨W₀, hW₀_cd, hW₀_cs, -, O, -, hKO, -, hW₀_eq⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 1) hΩ_bdd.isCompact_closure
      isOpen_univ (subset_univ _) hV₀.contDiffOn
  have hW₀_diff : Differentiable ℝ W₀ := hW₀_cd.differentiable one_ne_zero
  obtain ⟨M, hM_bound⟩ :=
    (hW₀_cs.fderiv ℝ).exists_bound_of_continuous (hW₀_cd.continuous_fderiv one_ne_zero)
  have hM_nonneg : 0 ≤ M := (norm_nonneg (fderiv ℝ W₀ 0)).trans (hM_bound 0)
  let r₀ : ℝ := (2 * (M + 1))⁻¹
  have hr₀_pos : 0 < r₀ := by positivity
  have hW_lip := norm_sub_le_of_norm_fderiv_le hM_nonneg hW₀_diff hM_bound
  have ht_small : ∀ t ∈ ball (0 : ℝ) r₀, |t| * M < 1 := by
    intro t ht; rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    have hr : r₀ * (M + 1) = 1 / 2 := by dsimp [r₀]; field_simp
    nlinarith [mul_lt_mul_of_pos_right ht (by positivity : 0 < M + 1)]
  have hfr_perturb : ∀ t ∈ ball (0 : ℝ) r₀,
      frontier (identityPerturb V₀ t '' Ω) = identityPerturb V₀ t '' frontier Ω := by
    intro t ht
    let homeo := identityPerturbHomeomorph hM_nonneg hW_lip (ht_small t ht)
    have h_eq_cl : EqOn (identityPerturb V₀ t) homeo (closure Ω) := fun x hx ↦ by
      simp [homeo, identityPerturb_def, hW₀_eq (hKO hx)]
    rw [h_eq_cl.mono subset_closure |>.image_eq, ← homeo.image_frontier Ω,
      ← (h_eq_cl.mono frontier_subset_closure).image_eq]
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun f ↦ f.ofLp 0, invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      left_inv := fun f ↦ by ext i; fin_cases i; rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, sq_abs]
        rfl }
  let Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun u ↦ γ (e1 u)
  have hL : 0 < L := hγ.1
  let s₁ : Set (EuclideanSpace ℝ (Fin 1)) := e1.symm '' Ico 0 (L / 2)
  let s₂ : Set (EuclideanSpace ℝ (Fin 1)) := e1.symm '' Ico (L / 2) L
  have hs₁_eq : s₁ = e1 ⁻¹' Ico 0 (L / 2) := by
    ext u; simp only [s₁, mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ (e1.apply_symm_apply x).symm ▸ hx,
      fun hu ↦ ⟨e1 u, hu, e1.symm_apply_apply u⟩⟩
  have hs₂_eq : s₂ = e1 ⁻¹' Ico (L / 2) L := by
    ext u; simp only [s₂, mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ (e1.apply_symm_apply x).symm ▸ hx,
      fun hu ↦ ⟨e1 u, hu, e1.symm_apply_apply u⟩⟩
  have hs₁_meas : MeasurableSet s₁ := hs₁_eq ▸ measurableSet_Ico.preimage e1.continuous.measurable
  have hs₂_meas : MeasurableSet s₂ := hs₂_eq ▸ measurableSet_Ico.preimage e1.continuous.measurable
  have hs₁_bdd : IsBounded s₁ := e1.symm.lipschitzWith.isBounded_image (isBounded_Ico 0 (L / 2))
  have hs₂_bdd : IsBounded s₂ := e1.symm.lipschitzWith.isBounded_image (isBounded_Ico (L / 2) L)
  have hcl_s₁ : closure s₁ = e1 ⁻¹' Icc 0 (L / 2) := by
    change closure (e1.symm.toHomeomorph '' Ico 0 (L / 2)) = _
    rw [← e1.symm.toHomeomorph.image_closure, closure_Ico (by linarith : (0 : ℝ) ≠ L / 2)]
    ext u; simp only [LinearIsometryEquiv.coe_toHomeomorph, mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ (e1.apply_symm_apply x).symm ▸ hx,
      fun hu ↦ ⟨e1 u, hu, e1.symm_apply_apply u⟩⟩
  have hcl_s₂ : closure s₂ = e1 ⁻¹' Icc (L / 2) L := by
    change closure (e1.symm.toHomeomorph '' Ico (L / 2) L) = _
    rw [← e1.symm.toHomeomorph.image_closure, closure_Ico (by linarith : L / 2 ≠ L)]
    ext u; simp only [LinearIsometryEquiv.coe_toHomeomorph, mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ (e1.apply_symm_apply x).symm ▸ hx,
      fun hu ↦ ⟨e1 u, hu, e1.symm_apply_apply u⟩⟩
  have hΦ_cd : ContDiffOn ℝ 1 Φ univ :=
    (hγ.2.2.1.comp e1.toContinuousLinearEquiv.contDiff).contDiffOn
  have hΦ_fderiv : ∀ u : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ Φ u = (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv γ (e1 u)) ∘L
        e1.toContinuousLinearEquiv.toContinuousLinearMap := fun u ↦
    (((hγ.2.2.1.differentiable one_ne_zero (e1 u)).hasDerivAt.hasFDerivAt).comp u
      e1.toContinuousLinearEquiv.hasFDerivAt).fderiv
  have hΦ_fderiv_inj : ∀ u : EuclideanSpace ℝ (Fin 1), Injective (fderiv ℝ Φ u) := by
    intro u w₁ w₂ hw; rw [hΦ_fderiv u] at hw
    exact e1.injective (smul_left_injective ℝ (hγ.2.2.2.2 (e1 u)) (by simpa using hw))
  have hΦ_inj₁ : InjOn Φ (closure s₁) := by
    rw [hcl_s₁]; intro u₁ hu₁ u₂ hu₂ heq
    exact e1.injective (hγ.2.2.2.1 ⟨hu₁.1, by linarith [hu₁.2]⟩ ⟨hu₂.1, by linarith [hu₂.2]⟩ heq)
  have hΦ_inj₂ : InjOn Φ (closure s₂) := by
    rw [hcl_s₂]; intro u₁ hu₁ u₂ hu₂ heq
    have hp : γ L = γ 0 := by simpa using hγ.2.1 0
    rcases eq_or_lt_of_le hu₁.2 with h1L | h1lt
    · rcases eq_or_lt_of_le hu₂.2 with h2L | h2lt
      · exact e1.injective (h1L.trans h2L.symm)
      · exfalso
        have h0 : γ 0 = γ (e1 u₂) := hp.symm.trans ((by simp [Φ, h1L] : γ L = Φ u₁).trans heq)
        linarith [hu₂.1, hγ.2.2.2.1 ⟨le_rfl, hL⟩ ⟨by linarith [hu₂.1], h2lt⟩ h0]
    · rcases eq_or_lt_of_le hu₂.2 with h2L | h2lt
      · exfalso
        have h0 : γ (e1 u₁) = γ 0 := heq.trans ((by simp [Φ, h2L] : Φ u₂ = γ L).trans hp)
        linarith [hu₁.1, hγ.2.2.2.1 ⟨by linarith [hu₁.1], h1lt⟩ ⟨le_rfl, hL⟩ h0]
      · exact e1.injective (hγ.2.2.2.1 ⟨by linarith [hu₁.1], h1lt⟩ ⟨by linarith [hu₂.1], h2lt⟩ heq)
  have hn_orth : ∀ u : EuclideanSpace ℝ (Fin 1),
      ‖curveOutwardNormal γ L (Φ u)‖ = 1 ∧
        ∀ w : EuclideanSpace ℝ (Fin 1),
          ⟪fderiv ℝ Φ u w, curveOutwardNormal γ L (Φ u)⟫_ℝ = 0 := fun u ↦ by
    refine ⟨?_, fun w ↦ ?_⟩
    · dsimp only [Φ]
      rw [hγ.curveOutwardNormal_apply_curve, curveParamOutwardNormal_apply, norm_smul,
        Real.norm_eq_abs, LinearIsometryEquiv.norm_map, curveParamUnitTangent_apply, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hγ.2.2.2.2 (e1 u)))]
      rcases hγ.curveOrientationSign_eq_one_or_neg_one with hσ | hσ <;> simp [hσ]
    · rw [hΦ_fderiv u]
      dsimp only [Φ, ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        hγ.curveOutwardNormal_apply_curve, curveParamOutwardNormal_apply,
        curveParamUnitTangent_apply, map_smul, real_inner_smul_left, inner_smul_right,
        inner_smul_right, EuclideanSpace.inner_self_curl2Dₗᵢ, mul_zero, mul_zero, mul_zero]
  have hd₁ := hasDerivAt_hypersurfacePatchIntegral_identityPerturb_zero (d := 2) one_le_two
    hs₁_meas hs₁_bdd isOpen_univ (subset_univ _) hΦ_cd hΦ_inj₁ (fun u _ ↦ hΦ_fderiv_inj u)
    (fun u _ ↦ hn_orth u) hφ hV₀
  have hd₂ := hasDerivAt_hypersurfacePatchIntegral_identityPerturb_zero (d := 2) one_le_two
    hs₂_meas hs₂_bdd isOpen_univ (subset_univ _) hΦ_cd hΦ_inj₂ (fun u _ ↦ hΦ_fderiv_inj u)
    (fun u _ ↦ hn_orth u) hφ hV₀
  have hsum := hd₁.add hd₂
  have himg_s₁ : Φ '' s₁ = γ '' Ico 0 (L / 2) := by ext x; simp [Φ, s₁]
  have himg_s₂ : Φ '' s₂ = γ '' Ico (L / 2) L := by ext x; simp [Φ, s₂]
  have hunion_fr : (Φ '' s₁) ∪ (Φ '' s₂) = frontier Ω := by
    rw [himg_s₁, himg_s₂, ← image_union, Ico_union_Ico_eq_Ico (by linarith) (by linarith),
      hγ.image_Ico_eq_image_Icc, hfr]
  have hdisj_fr : Disjoint (Φ '' s₁) (Φ '' s₂) := by
    rw [himg_s₁, himg_s₂, disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    linarith [ha.2, hb.1, hγ.2.2.2.1 ⟨ha.1, by linarith [ha.2]⟩ ⟨by linarith [hb.1], hb.2⟩ hab.symm]
  have hmeas_A₂ : MeasurableSet (Φ '' s₂) := by
    rw [himg_s₂]
    have he := hγ.2.2.1.continuous.continuousOn.measurableEmbedding measurableSet_Ico hγ.2.2.2.1
    have hsub : γ '' Ico (L / 2) L =
        (Ico 0 L).domRestrict γ '' (((↑) : Ico 0 L → ℝ) ⁻¹' Ico (L / 2) L) := by
      ext x; simp only [mem_image, Subtype.exists, domRestrict_apply, mem_preimage]
      exact ⟨fun ⟨s, hs, hxs⟩ ↦ ⟨s, ⟨by linarith [hs.1], hs.2⟩, hs, hxs⟩,
        fun ⟨s, _, hs, hxs⟩ ↦ ⟨s, hs, hxs⟩⟩
    rw [hsub]; exact he.measurableSet_image.mpr (measurable_subtypeVal measurableSet_Ico)
  have hint_rhs : IntegrableOn
      (fun x ↦ ⟪∇ φ x, V₀ x⟫_ℝ + φ x * tangentialDivergence (curveOutwardNormal γ L) V₀ x)
      (frontier Ω) μHE[1] := by
    have : IsFiniteMeasure ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (frontier Ω)) :=
      ⟨by rw [Measure.restrict_apply_univ, hfr]; exact hγ.measure_image_Icc_lt_top⟩
    have hc_grad : Continuous (∇ φ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
        (hφ.continuous_fderiv one_ne_zero)
    have hc_div : Continuous (MeasureTheory.fderivDivergence V₀) := by
      rw [MeasureTheory.fderivDivergence_def]; refine continuous_finsetSum _ fun j _ ↦ ?_
      let pj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
      exact ((pj.contDiff.comp hV₀).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hm_tdiv : Measurable (tangentialDivergence (curveOutwardNormal γ L) V₀) := by
      rw [tangentialDivergence_def]
      exact hc_div.measurable.sub ((continuous_inner (𝕜 := ℝ)).measurable.comp
        ((isBoundedBilinearMap_apply.continuous.measurable.comp
          ((hV₀.continuous_fderiv one_ne_zero).measurable.prodMk
            hγ.measurable_curveOutwardNormal)).prodMk hγ.measurable_curveOutwardNormal))
    have hK_fr : IsCompact (frontier Ω) := hfr ▸ isCompact_Icc.image hγ.2.2.1.continuous
    have hc_in : Continuous (fun x ↦ ⟪∇ φ x, V₀ x⟫_ℝ) := hc_grad.inner hV₀.continuous
    obtain ⟨C₁, hC₁⟩ := hK_fr.exists_bound_of_continuousOn hc_in.continuousOn
    obtain ⟨C₂, hC₂⟩ := hK_fr.exists_bound_of_continuousOn hφ.continuous.continuousOn
    obtain ⟨C₃, hC₃⟩ := hK_fr.exists_bound_of_continuousOn hc_div.continuousOn
    obtain ⟨C₄, hC₄⟩ := hK_fr.exists_bound_of_continuousOn
      (hV₀.continuous_fderiv one_ne_zero).norm.continuousOn
    refine Integrable.mono' (integrable_const (max C₁ 0 + max C₂ 0 * (max C₃ 0 + max C₄ 0)))
      (hc_in.measurable.add (hφ.continuous.measurable.mul hm_tdiv)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    have hn1 : ‖curveOutwardNormal γ L x‖ = 1 := hγ.norm_curveOutwardNormal_eq_one (hfr ▸ hx)
    have htd_le : ‖tangentialDivergence (curveOutwardNormal γ L) V₀ x‖ ≤ max C₃ 0 + max C₄ 0 := by
      rw [tangentialDivergence_apply]
      have h_in : ‖⟪fderiv ℝ V₀ x (curveOutwardNormal γ L x), curveOutwardNormal γ L x⟫_ℝ‖ ≤
          max C₄ 0 := by
        calc ‖⟪fderiv ℝ V₀ x (curveOutwardNormal γ L x), curveOutwardNormal γ L x⟫_ℝ‖
            ≤ (‖fderiv ℝ V₀ x‖ * ‖curveOutwardNormal γ L x‖) * ‖curveOutwardNormal γ L x‖ :=
              (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
                ((fderiv ℝ V₀ x).le_opNorm _) (norm_nonneg _))
          _ = ‖fderiv ℝ V₀ x‖ := by rw [hn1, mul_one, mul_one]
          _ ≤ max C₄ 0 := (show ‖‖fderiv ℝ V₀ x‖‖ ≤ C₄ from hC₄ x hx).trans (le_max_left C₄ 0)
            |> le_of_eq_of_le (by simp)
      exact (norm_sub_le _ _).trans (add_le_add ((hC₃ x hx).trans (le_max_left C₃ 0)) h_in)
    exact ((norm_add_le _ _).trans (by rw [norm_mul])).trans (add_le_add
      ((hC₁ x hx).trans (le_max_left C₁ 0))
      (mul_le_mul ((hC₂ x hx).trans (le_max_left C₂ 0)) htd_le (norm_nonneg _)
        (le_max_right C₂ 0)))
  change HasDerivAt _ _ 0 at hsum
  have hrhs_eq :
      (∫ x in Φ '' s₁,
          (⟪∇ φ x, V₀ x⟫_ℝ +
            φ x * tangentialDivergence (curveOutwardNormal γ L) V₀ x) ∂μHE[2 - 1]) +
        (∫ x in Φ '' s₂,
          (⟪∇ φ x, V₀ x⟫_ℝ +
            φ x * tangentialDivergence (curveOutwardNormal γ L) V₀ x) ∂μHE[2 - 1]) =
      ∫ x in frontier Ω,
        (⟪∇ φ x, V₀ x⟫_ℝ + φ x * tangentialDivergence (curveOutwardNormal γ L) V₀ x) ∂μHE[1] := by
    change (∫ x in Φ '' s₁, _ ∂μHE[1]) + (∫ x in Φ '' s₂, _ ∂μHE[1]) = _
    rw [← setIntegral_union hdisj_fr hmeas_A₂
      (hint_rhs.mono_set (hunion_fr ▸ subset_union_left))
      (hint_rhs.mono_set (hunion_fr ▸ subset_union_right)), hunion_fr]
  rw [hrhs_eq] at hsum
  refine hsum.congr_of_eventuallyEq (eventually_of_mem (ball_mem_nhds 0 hr₀_pos) fun t ht ↦ ?_)
  change (∫ y in frontier (identityPerturb V₀ t '' Ω), φ y ∂μHE[1]) =
    (∫ y in identityPerturb V₀ t '' (Φ '' s₁), φ y ∂μHE[1]) +
      (∫ y in identityPerturb V₀ t '' (Φ '' s₂), φ y ∂μHE[1])
  let homeo := identityPerturbHomeomorph hM_nonneg hW_lip (ht_small t ht)
  have h_eq_fr : EqOn (identityPerturb V₀ t) homeo (frontier Ω) := fun x hx ↦ by
    simp [homeo, identityPerturb_def, hW₀_eq (hKO (frontier_subset_closure hx))]
  have hsub₁ : Φ '' s₁ ⊆ frontier Ω := hunion_fr ▸ subset_union_left
  have hsub₂ : Φ '' s₂ ⊆ frontier Ω := hunion_fr ▸ subset_union_right
  have hdisj_t : Disjoint (identityPerturb V₀ t '' (Φ '' s₁))
      (identityPerturb V₀ t '' (Φ '' s₂)) := by
    rw [(h_eq_fr.mono hsub₁).image_eq, (h_eq_fr.mono hsub₂).image_eq, disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact disjoint_left.mp hdisj_fr ha (homeo.injective hab ▸ hb)
  have hmeas_t₂ : MeasurableSet (identityPerturb V₀ t '' (Φ '' s₂)) := by
    rw [(h_eq_fr.mono hsub₂).image_eq]
    exact homeo.measurableEmbedding.measurableSet_image.mpr hmeas_A₂
  have hunion_t : (identityPerturb V₀ t '' (Φ '' s₁)) ∪ (identityPerturb V₀ t '' (Φ '' s₂)) =
      frontier (identityPerturb V₀ t '' Ω) := by
    rw [← image_union, hunion_fr, hfr_perturb t ht]
  have hfin_t : μHE[1] (frontier (identityPerturb V₀ t '' Ω)) < ⊤ := by
    rw [hfr_perturb t ht, h_eq_fr.image_eq]
    have hlip_W : LipschitzWith ⟨1 + |t| * M, by positivity⟩ homeo := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]; exact (bilipschitz_identityPerturb hW_lip t x y).2
    exact (hlip_W.lipschitzOnWith.euclideanHausdorffMeasure_image_le 1).trans_lt
      (ENNReal.mul_lt_top (ENNReal.coe_lt_top) (hfr ▸ hγ.measure_image_Icc_lt_top))
  have hint_t : IntegrableOn φ (frontier (identityPerturb V₀ t '' Ω)) μHE[1] := by
    have : IsFiniteMeasure ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (frontier (identityPerturb V₀ t '' Ω))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin_t⟩
    have hK_t : IsCompact (frontier (identityPerturb V₀ t '' Ω)) := by
      rw [hfr_perturb t ht, h_eq_fr.image_eq]
      exact (hfr ▸ isCompact_Icc.image hγ.2.2.1.continuous).image homeo.continuous
    obtain ⟨Cφ, hCφ⟩ := hK_t.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine Integrable.mono' (integrable_const (max Cφ 0))
      hφ.continuous.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    exact (hCφ y hy).trans (le_max_left _ _)
  rw [← hunion_t, setIntegral_union hdisj_t hmeas_t₂
    (hint_t.mono_set (hunion_t ▸ subset_union_left))
    (hint_t.mono_set (hunion_t ▸ subset_union_right))]

/-- **Planar tangential-divergence curvature identity**:
$\int_{\partial\Omega} \mathrm{div}_\Gamma V_0 \, d\mathcal{H}^1_{\mathrm{E}} =
\int_{\partial\Omega} H \langle V_0, \nu \rangle \, d\mathcal{H}^1_{\mathrm{E}}$. -/
theorem integral_tangentialDivergence_eq_integral_curveMeanCurvature
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (hγ2 : ContDiff ℝ 2 γ)
    (hfr : frontier Ω = γ '' Icc 0 L)
    {V₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hV₀ : ContDiff ℝ 1 V₀) :
    (∫ x in frontier Ω, tangentialDivergence (curveOutwardNormal γ L) V₀ x ∂μHE[1]) =
      ∫ x in frontier Ω,
        curveMeanCurvature γ L x * ⟪V₀ x, curveOutwardNormal γ L x⟫_ℝ ∂μHE[1] := by
  have hL : 0 < L := hγ.1
  have hc_d : Continuous (deriv γ) := hγ.2.2.1.continuous_deriv le_rfl
  have hd_diff : Differentiable ℝ (deriv γ) := hγ2.differentiable_deriv_two
  have hspeed_pos : ∀ s : ℝ, 0 < ‖deriv γ s‖ := fun s ↦ norm_pos_iff.mpr (hγ.2.2.2.2 s)
  have hspeed_diff : Differentiable ℝ (fun u ↦ ‖deriv γ u‖) := fun s ↦ by
    have hsq := (hd_diff s).hasDerivAt.inner ℝ (hd_diff s).hasDerivAt
    have hsqrt := hsq.sqrt
      (by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (hspeed_pos s).ne')
    have heq : (fun u ↦ √⟪deriv γ u, deriv γ u⟫_ℝ) = fun u ↦ ‖deriv γ u‖ := by
      ext u; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq] at hsqrt; exact hsqrt.differentiableAt
  have hτ_diff : Differentiable ℝ (curveParamUnitTangent γ) := by
    rw [curveParamUnitTangent_def]
    exact (hspeed_diff.inv fun s ↦ (hspeed_pos s).ne').smul hd_diff
  have hτ_unit : ∀ s : ℝ, ‖curveParamUnitTangent γ s‖ = 1 := fun s ↦ by
    rw [curveParamUnitTangent_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (hspeed_pos s).ne']
  have hν_unit : ∀ s : ℝ, ‖curveParamOutwardNormal γ L s‖ = 1 := fun s ↦ by
    rw [curveParamOutwardNormal_apply, norm_smul, Real.norm_eq_abs,
      LinearIsometryEquiv.norm_map, hτ_unit s, mul_one]
    rcases hγ.curveOrientationSign_eq_one_or_neg_one with hσ | hσ <;> simp [hσ]
  have hτν_orth : ∀ s : ℝ, ⟪curveParamUnitTangent γ s, curveParamOutwardNormal γ L s⟫_ℝ = 0 :=
    fun s ↦ by rw [curveParamOutwardNormal_apply, inner_smul_right,
      EuclideanSpace.inner_self_curl2Dₗᵢ, mul_zero]
  have hτ'_orth_τ : ∀ s : ℝ,
      ⟪deriv (curveParamUnitTangent γ) s, curveParamUnitTangent γ s⟫_ℝ = 0 := fun s ↦ by
    have hc := (hτ_diff s).hasDerivAt.inner ℝ (hτ_diff s).hasDerivAt
    have hconst : (fun u ↦ ⟪curveParamUnitTangent γ u, curveParamUnitTangent γ u⟫_ℝ) =
        fun _ ↦ 1 := by ext u; rw [real_inner_self_eq_norm_sq, hτ_unit u, one_pow]
    have h0 := (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ congrFun hconst u)
    linarith [hc.unique h0,
      real_inner_comm (curveParamUnitTangent γ s) (deriv (curveParamUnitTangent γ) s)]
  have hτ_orth_ν : ∀ s : ℝ,
      ⟪deriv (curveParamUnitTangent γ) s, curveParamOutwardNormal γ L s⟫_ℝ =
        -(‖deriv γ s‖ * curveParamMeanCurvature γ L s) := fun s ↦ by
    have hderiv_γ : (fun u ↦ ‖deriv γ u‖ • curveParamUnitTangent γ u) = deriv γ := by
      ext u; rw [curveParamUnitTangent_apply, smul_inv_smul₀ (hspeed_pos u).ne']
    have hprod := ((hspeed_diff s).hasDerivAt.smul (hτ_diff s).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (congrFun hderiv_γ u).symm)
    have hinner_dd := congrArg (fun v ↦ ⟪v, curveParamOutwardNormal γ L s⟫_ℝ) hprod.deriv
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hτν_orth s, mul_zero,
      add_zero] at hinner_dd
    rw [curveParamMeanCurvature_apply]
    have hne : ‖deriv γ s‖ ≠ 0 := (hspeed_pos s).ne'; field_simp [hne]; linarith
  have hτ'_frame : ∀ s : ℝ, deriv (curveParamUnitTangent γ) s =
      -(‖deriv γ s‖ * curveParamMeanCurvature γ L s) • curveParamOutwardNormal γ L s := by
    intro s
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then curveParamUnitTangent γ s else curveParamOutwardNormal γ L s
    have hon : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
      · change ⟪curveParamUnitTangent γ s, curveParamUnitTangent γ s⟫_ℝ = 1
        rw [real_inner_self_eq_norm_sq, hτ_unit s, one_pow]
      · exact hτν_orth s
      · change ⟪curveParamOutwardNormal γ L s, curveParamUnitTangent γ s⟫_ℝ = 0
        rw [real_inner_comm]; exact hτν_orth s
      · change ⟪curveParamOutwardNormal γ L s, curveParamOutwardNormal γ L s⟫_ℝ = 1
        rw [real_inner_self_eq_norm_sq, hν_unit s, one_pow]
    let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := OrthonormalBasis.mk hon
      (top_le_iff.mpr (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)))
    have hsum := b.sum_repr (deriv (curveParamUnitTangent γ) s); rw [Fin.sum_univ_two] at hsum
    have hb0 : b 0 = curveParamUnitTangent γ s := by simp [b, v]
    have hb1 : b 1 = curveParamOutwardNormal γ L s := by simp [b, v]
    have hcoord : deriv (curveParamUnitTangent γ) s =
        ⟪deriv (curveParamUnitTangent γ) s, curveParamUnitTangent γ s⟫_ℝ •
          curveParamUnitTangent γ s +
        ⟪deriv (curveParamUnitTangent γ) s, curveParamOutwardNormal γ L s⟫_ℝ •
          curveParamOutwardNormal γ L s := by
      simpa [OrthonormalBasis.repr_apply_apply, hb0, hb1, real_inner_comm] using hsum.symm
    rw [hcoord, hτ'_orth_τ s, hτ_orth_ν s, zero_smul, zero_add, neg_smul]
  let φ_τ : ℝ → ℝ := fun s ↦ ⟪V₀ (γ s), curveParamUnitTangent γ s⟫_ℝ
  have hV₀_diff : Differentiable ℝ V₀ := hV₀.differentiable one_ne_zero
  have hVγ_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ V₀ (γ u)) (fderiv ℝ V₀ (γ s) (deriv γ s)) s :=
    fun s ↦ (hV₀_diff (γ s)).hasFDerivAt.comp_hasDerivAt s
      (hγ.2.2.1.differentiable one_ne_zero s).hasDerivAt
  have hLHS_pt : ∀ s : ℝ,
      ‖deriv γ s‖ * tangentialDivergence (curveOutwardNormal γ L) V₀ (γ s) =
        ⟪fderiv ℝ V₀ (γ s) (deriv γ s), curveParamUnitTangent γ s⟫_ℝ := fun s ↦ by
    have hmem : γ s ∈ γ '' Icc 0 L := by
      rw [← hγ.image_Ico_eq_image_Icc]; obtain ⟨k, hk⟩ := exists_mem_Ico_zsmul hL s
      exact ⟨s - k • L, hk, ((sub_add_cancel s (k • L)) ▸ hγ.2.1.zsmul k (s - k • L)).symm⟩
    rw [tangentialDivergence_fin_two_eq_inner (curveOutwardNormal γ L) (hV₀_diff (γ s))
      (hτ_unit s) (hγ.norm_curveOutwardNormal_eq_one hmem)
      (by rw [hγ.curveOutwardNormal_apply_curve]; exact hτν_orth s)]
    conv_rhs => rw [show deriv γ s = ‖deriv γ s‖ • curveParamUnitTangent γ s by
      rw [curveParamUnitTangent_apply, smul_inv_smul₀ (hspeed_pos s).ne'],
      map_smul, real_inner_smul_left]
  have hRHS_pt : ∀ s : ℝ,
      ‖deriv γ s‖ *
          (curveMeanCurvature γ L (γ s) * ⟪V₀ (γ s), curveOutwardNormal γ L (γ s)⟫_ℝ) =
        -⟪V₀ (γ s), deriv (curveParamUnitTangent γ) s⟫_ℝ := fun s ↦ by
    rw [hγ.curveMeanCurvature_apply_curve, hγ.curveOutwardNormal_apply_curve, hτ'_frame s,
      inner_smul_right]; ring
  have hdiff_φτ : ∀ s : ℝ, HasDerivAt φ_τ
      (⟪fderiv ℝ V₀ (γ s) (deriv γ s), curveParamUnitTangent γ s⟫_ℝ +
        ⟪V₀ (γ s), deriv (curveParamUnitTangent γ) s⟫_ℝ) s := fun s ↦ by
    have h := (hVγ_deriv s).inner ℝ (hτ_diff s).hasDerivAt; rwa [add_comm] at h
  have hcont_1 : Continuous (fun s ↦
      ⟪fderiv ℝ V₀ (γ s) (deriv γ s), curveParamUnitTangent γ s⟫_ℝ) :=
    (((hV₀.continuous_fderiv one_ne_zero).comp hγ.2.2.1.continuous).clm_apply hc_d).inner
      ((hc_d.norm.inv₀ fun s ↦ (hspeed_pos s).ne').smul hc_d)
  have hcont_2 : Continuous (fun s ↦ ⟪V₀ (γ s), deriv (curveParamUnitTangent γ) s⟫_ℝ) := by
    have heq : (fun s ↦ ⟪V₀ (γ s), deriv (curveParamUnitTangent γ) s⟫_ℝ) =
        fun s ↦ -(‖deriv γ s‖ *
          (curveParamMeanCurvature γ L s * ⟪V₀ (γ s), curveParamOutwardNormal γ L s⟫_ℝ)) := by
      ext s; have h := hRHS_pt s
      rw [hγ.curveMeanCurvature_apply_curve, hγ.curveOutwardNormal_apply_curve] at h; linarith
    rw [heq]
    have hνc : Continuous (curveParamOutwardNormal γ L) :=
      (continuous_const (y := (curveOrientationSign γ L : ℝ))).smul
        (EuclideanSpace.curl2Dₗᵢ.continuous.comp
          ((hc_d.norm.inv₀ fun s ↦ (hspeed_pos s).ne').smul hc_d))
    exact (hc_d.norm.mul ((continuous_curveParamMeanCurvature hγ hγ2).mul
      ((hV₀.continuous.comp hγ.2.2.1.continuous).inner hνc))).neg
  have hper_φτ : Periodic φ_τ L := fun s ↦ by
    simp only [φ_τ, curveParamUnitTangent_apply, hγ.2.1 s, periodic_deriv_of_periodic hγ.2.1 s]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hdiff_φτ s) ((hcont_1.add hcont_2).intervalIntegrable 0 L)
  have h0L : φ_τ L - φ_τ 0 = 0 := by have h0 := hper_φτ 0; rw [zero_add] at h0; rw [h0, sub_self]
  rw [h0L, intervalIntegral.integral_add (hcont_1.intervalIntegrable 0 L)
    (hcont_2.intervalIntegrable 0 L)] at hftc
  rw [hfr, integral_image_curve_eq_intervalIntegral hγ, integral_image_curve_eq_intervalIntegral hγ]
  have hint1 : (∫ s in (0 : ℝ)..L,
        ‖deriv γ s‖ • tangentialDivergence (curveOutwardNormal γ L) V₀ (γ s)) =
      ∫ s in (0 : ℝ)..L, ⟪fderiv ℝ V₀ (γ s) (deriv γ s), curveParamUnitTangent γ s⟫_ℝ :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [smul_eq_mul, hLHS_pt s]
  have hint2 : (∫ s in (0 : ℝ)..L, ‖deriv γ s‖ •
        (curveMeanCurvature γ L (γ s) * ⟪V₀ (γ s), curveOutwardNormal γ L (γ s)⟫_ℝ)) =
      -(∫ s in (0 : ℝ)..L, ⟪V₀ (γ s), deriv (curveParamUnitTangent γ) s⟫_ℝ) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [smul_eq_mul, hRHS_pt s]
  rw [hint1, hint2]; linarith

/-- **Planar perimeter / mean-curvature variation**:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}
\mathcal{H}^1_{\mathrm{E}}(\partial(F_t(\Omega))) =
\int_{\partial\Omega} H\,\langle V_0, \nu \rangle\,d\mathcal{H}^1_{\mathrm{E}}$. -/
theorem hasDerivAt_planarPerimeter_identityPerturb_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : IsRegularSimpleClosedCurve γ L) (hγ2 : ContDiff ℝ 2 γ) (hΩ_bdd : IsBounded Ω)
    (hfr : frontier Ω = γ '' Icc 0 L)
    {V₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hV₀ : ContDiff ℝ 1 V₀) :
    HasDerivAt
      (fun t : ℝ ↦ (μHE[1]).real (frontier (identityPerturb V₀ t '' Ω)))
      (∫ x in frontier Ω,
        curveMeanCurvature γ L x * ⟪V₀ x, curveOutwardNormal γ L x⟫_ℝ ∂μHE[1]) 0 := by
  have h1 := hasDerivAt_planarBoundaryIntegral_identityPerturb_zero hγ hΩ_bdd hfr
    (contDiff_const (c := (1 : ℝ))) hV₀
  have h_eq_rhs :
      (∫ x in frontier Ω,
        (⟪∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x, V₀ x⟫_ℝ +
          (1 : ℝ) * tangentialDivergence (curveOutwardNormal γ L) V₀ x) ∂μHE[1]) =
      ∫ x in frontier Ω,
        curveMeanCurvature γ L x * ⟪V₀ x, curveOutwardNormal γ L x⟫_ℝ ∂μHE[1] := by
    rw [← integral_tangentialDivergence_eq_integral_curveMeanCurvature hγ hγ2 hfr hV₀]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_
    have hgrad : ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x = 0 := by simp [gradient]
    simp [hgrad]
  rw [h_eq_rhs] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp only; rw [setIntegral_const, smul_eq_mul, mul_one])

/-! ### Circle benchmarks (counterclockwise and clockwise) -/

/-- Counterclockwise circle parametrization $\gamma_{x_0, R}(s) = x_0 + (R\cos s, R\sin s)$. -/
def planarCircleCurve (x₀ : EuclideanSpace ℝ (Fin 2)) (R s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x₀ + WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]

/-- Definitional formula for `PaperLib.Calculus.planarCircleCurve`. -/
theorem planarCircleCurve_def (x₀ : EuclideanSpace ℝ (Fin 2)) (R s : ℝ) :
    planarCircleCurve x₀ R s = x₀ + WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s] := by rfl

/-- Clockwise circle parametrization $\gamma^{\mathrm{cw}}_{x_0, R}(s) = \gamma_{x_0, R}(-s)$. -/
def planarClockwiseCircleCurve (x₀ : EuclideanSpace ℝ (Fin 2)) (R s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  planarCircleCurve x₀ R (-s)

/-- Definitional formula for `PaperLib.Calculus.planarClockwiseCircleCurve`. -/
theorem planarClockwiseCircleCurve_def (x₀ : EuclideanSpace ℝ (Fin 2)) (R s : ℝ) :
    planarClockwiseCircleCurve x₀ R s = planarCircleCurve x₀ R (-s) := by rfl

/-- Smoothness ($C^\infty$) of `PaperLib.Calculus.planarCircleCurve`. -/
theorem contDiff_planarCircleCurve (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    ContDiff ℝ ∞ (planarCircleCurve x₀ R) := by
  have h1 : ContDiff ℝ ∞ (fun s : ℝ ↦ ![R * Real.cos s, R * Real.sin s]) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.mul Real.contDiff_sin
  exact contDiff_const.add
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp h1)

/-- Smoothness ($C^\infty$) of `PaperLib.Calculus.planarClockwiseCircleCurve`. -/
theorem contDiff_planarClockwiseCircleCurve (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    ContDiff ℝ ∞ (planarClockwiseCircleCurve x₀ R) :=
  (contDiff_planarCircleCurve x₀ R).comp contDiff_neg

private lemma planarCircleCurve_eq_circleMap (x₀ : EuclideanSpace ℝ (Fin 2)) (R s : ℝ) :
    Complex.orthonormalBasisOneI.repr.symm (planarCircleCurve x₀ R s) =
      circleMap (Complex.orthonormalBasisOneI.repr.symm x₀) R s := by
  apply Complex.ext
  · simp [planarCircleCurve_def, Complex.orthonormalBasisOneI_repr_symm_apply, circleMap,
      Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  · simp [planarCircleCurve_def, Complex.orthonormalBasisOneI_repr_symm_apply, circleMap,
      Complex.exp_mul_I, Complex.sin_ofReal_re, Complex.cos_ofReal_im]

private lemma deriv_planarCircleCurve (x₀ : EuclideanSpace ℝ (Fin 2)) (R s : ℝ) :
    deriv (planarCircleCurve x₀ R) s = WithLp.toLp 2 ![-R * Real.sin s, R * Real.cos s] := by
  have hpi : HasDerivAt (fun u : ℝ ↦ ![R * Real.cos u, R * Real.sin u])
      ![-R * Real.sin s, R * Real.cos s] s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [mul_neg] using (Real.hasDerivAt_cos s).const_mul R
    · simpa using (Real.hasDerivAt_sin s).const_mul R
  exact ((((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt
    ).comp_hasDerivAt s hpi).const_add x₀).deriv

private lemma deriv_deriv_planarCircleCurve (x₀ : EuclideanSpace ℝ (Fin 2)) (R s : ℝ) :
    deriv (deriv (planarCircleCurve x₀ R)) s =
      WithLp.toLp 2 ![-R * Real.cos s, -R * Real.sin s] := by
  rw [funext (deriv_planarCircleCurve x₀ R)]
  have hpi : HasDerivAt (fun u : ℝ ↦ ![-R * Real.sin u, R * Real.cos u])
      ![-R * Real.cos s, -R * Real.sin s] s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using (Real.hasDerivAt_sin s).const_mul (-R)
    · simpa [mul_neg] using (Real.hasDerivAt_cos s).const_mul R
  exact (((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt
    ).comp_hasDerivAt s hpi).deriv

private lemma norm_circle_tangent {R : ℝ} (hR : 0 < R) (s : ℝ) :
    ‖WithLp.toLp 2 ![-R * Real.sin s, R * Real.cos s]‖ = R := by
  refine (sq_eq_sq₀ (norm_nonneg _) hR.le).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [Real.cos_sq_add_sin_sq s]

private lemma deriv_planarClockwiseCircleCurve (x₀ : EuclideanSpace ℝ (Fin 2)) (R s : ℝ) :
    deriv (planarClockwiseCircleCurve x₀ R) s = -deriv (planarCircleCurve x₀ R) (-s) := by
  have hc := HasDerivAt.scomp s (((contDiff_planarCircleCurve x₀ R).differentiable
    (by simp : (∞ : ℕ∞ω) ≠ 0) (-s)).hasDerivAt) (hasDerivAt_neg s)
  rw [show planarClockwiseCircleCurve x₀ R = planarCircleCurve x₀ R ∘ Neg.neg from rfl,
    hc.deriv, neg_one_smul]

/-- For every $R > 0$, `PaperLib.Calculus.planarCircleCurve x₀ R` is a regular simple closed curve
of period $2\pi$. -/
theorem isRegularSimpleClosedCurve_planarCircleCurve
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    IsRegularSimpleClosedCurve (planarCircleCurve x₀ R) (2 * Real.pi) := by
  refine isRegularSimpleClosedCurve_iff.mpr ⟨Real.two_pi_pos, ?_, ?_, ?_, ?_⟩
  · intro s; simp [planarCircleCurve_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · exact (contDiff_planarCircleCurve x₀ R).of_le (by simp)
  · intro s₁ hs₁ s₂ hs₂ heq
    have hcm := congrArg Complex.orthonormalBasisOneI.repr.symm heq
    rw [planarCircleCurve_eq_circleMap, planarCircleCurve_eq_circleMap] at hcm
    exact injOn_circleMap_of_abs_sub_le' hR.ne' (by linarith) hs₁ hs₂ hcm
  · intro s h0
    have hnorm : ‖deriv (planarCircleCurve x₀ R) s‖ = R := by
      rw [deriv_planarCircleCurve]; exact norm_circle_tangent hR s
    rw [h0, norm_zero] at hnorm; linarith

/-- For every $R > 0$, `PaperLib.Calculus.planarClockwiseCircleCurve x₀ R` is a regular simple
closed curve of period $2\pi$. -/
theorem isRegularSimpleClosedCurve_planarClockwiseCircleCurve
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    IsRegularSimpleClosedCurve (planarClockwiseCircleCurve x₀ R) (2 * Real.pi) := by
  have hccw := isRegularSimpleClosedCurve_planarCircleCurve x₀ hR
  refine isRegularSimpleClosedCurve_iff.mpr ⟨Real.two_pi_pos, ?_, ?_, ?_, ?_⟩
  · intro s; simp only [planarClockwiseCircleCurve_def]
    rw [show -(s + 2 * Real.pi) = -s - 2 * Real.pi by ring]; exact hccw.2.1.sub_eq (-s)
  · exact (contDiff_planarClockwiseCircleCurve x₀ R).of_le (by simp)
  · intro s₁ hs₁ s₂ hs₂ heq
    have hcm := congrArg Complex.orthonormalBasisOneI.repr.symm heq
    simp only [planarClockwiseCircleCurve_def] at hcm
    rw [planarCircleCurve_eq_circleMap, planarCircleCurve_eq_circleMap] at hcm
    have h_inj := injOn_circleMap_of_abs_sub_le (a := -2 * Real.pi) (b := 0)
      (c := Complex.orthonormalBasisOneI.repr.symm x₀) hR.ne' (by simp [abs_of_pos Real.two_pi_pos])
    have hin : ∀ s ∈ Ico 0 (2 * Real.pi), -s ∈ Set.uIoc (-2 * Real.pi) 0 := fun s hs ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.two_pi_pos])]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    linarith [h_inj (hin s₁ hs₁) (hin s₂ hs₂) hcm]
  · intro s h0
    rw [deriv_planarClockwiseCircleCurve, neg_eq_zero] at h0; exact hccw.2.2.2.2 (-s) h0

/-- For every $R > 0$, `frontier (ball x₀ R) = planarCircleCurve x₀ R '' Icc 0 (2 * Real.pi)`. -/
theorem frontier_ball_eq_image_planarCircleCurve
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    frontier (Metric.ball x₀ R) = planarCircleCurve x₀ R '' Icc 0 (2 * Real.pi) := by
  rw [frontier_ball x₀ hR.ne']; ext x; constructor
  · intro hx; rw [mem_sphere_iff_norm] at hx
    let z : ℂ := Complex.orthonormalBasisOneI.repr.symm (x - x₀)
    have hz_polar := Complex.norm_mul_exp_arg_mul_I z
    rw [LinearIsometryEquiv.norm_map, hx] at hz_polar
    let θ := Complex.arg z
    have hθ_mod : toIocMod Real.two_pi_pos 0 θ ∈ Ioc 0 (2 * Real.pi) := by
      simpa using toIocMod_mem_Ioc Real.two_pi_pos 0 θ
    let s := toIocMod Real.two_pi_pos 0 θ
    refine ⟨s, Ioc_subset_Icc_self hθ_mod, Complex.orthonormalBasisOneI.repr.symm.injective ?_⟩
    rw [planarCircleCurve_eq_circleMap, circleMap]
    let f : ℝ → ℂ := fun t ↦ Complex.exp (t * Complex.I)
    have hper : Function.Periodic f (2 * Real.pi) := fun t ↦ by
      dsimp only [f]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add,
        show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; rfl,
        Complex.exp_two_pi_mul_I, mul_one]
    have hexp : f s = f θ := by
      rw [show s = θ - toIocDiv Real.two_pi_pos 0 θ • (2 * Real.pi) from rfl]
      exact hper.sub_zsmul_eq (toIocDiv Real.two_pi_pos 0 θ)
    have hsub : Complex.orthonormalBasisOneI.repr.symm x =
        Complex.orthonormalBasisOneI.repr.symm x₀ + z := by rw [← map_add]; congr 1; simp
    rw [hsub]; change Complex.orthonormalBasisOneI.repr.symm x₀ + ↑R * f s = _
    rw [hexp]; simpa [f, θ] using congrArg (Complex.orthonormalBasisOneI.repr.symm x₀ + ·) hz_polar
  · rintro ⟨s, -, rfl⟩
    rw [mem_sphere_iff_norm, planarCircleCurve_def, add_sub_cancel_left]
    refine (sq_eq_sq₀ (norm_nonneg _) hR.le).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [Real.cos_sq_add_sin_sq s]

/-- On $S(x_0, R)$ ($R > 0$), `PaperLib.Calculus.curveOutwardNormal` for the counterclockwise circle
equals $R^{-1}(x - x_0)$. -/
theorem curveOutwardNormal_planarCircleCurve
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere x₀ R) :
    curveOutwardNormal (planarCircleCurve x₀ R) (2 * Real.pi) x = R⁻¹ • (x - x₀) := by
  have hfr := frontier_ball_eq_image_planarCircleCurve x₀ hR
  rw [← frontier_ball x₀ hR.ne', hfr] at hx; obtain ⟨s, -, rfl⟩ := hx
  rw [(isRegularSimpleClosedCurve_planarCircleCurve x₀ hR).curveOutwardNormal_apply_curve,
    curveParamOutwardNormal_apply, curveParamUnitTangent_apply]
  have hσ : curveOrientationSign (planarCircleCurve x₀ R) (2 * Real.pi) = 1 := by
    rw [curveOrientationSign_def, funext (planarCircleCurve_eq_circleMap x₀ R)]
    exact TauCeti.Contour.jordanSign_circleMap _ hR.ne'
  rw [hσ, Int.cast_one, one_smul, deriv_planarCircleCurve, norm_circle_tangent hR s,
    map_smul, planarCircleCurve_def, add_sub_cancel_left]
  ext i; fin_cases i <;> simp [EuclideanSpace.curl2Dₗᵢ_apply_zero,
    EuclideanSpace.curl2Dₗᵢ_apply_one]

/-- On $S(x_0, R)$ ($R > 0$), `PaperLib.Calculus.curveMeanCurvature` for the counterclockwise circle
equals $R^{-1} > 0$. -/
theorem curveMeanCurvature_planarCircleCurve
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere x₀ R) :
    curveMeanCurvature (planarCircleCurve x₀ R) (2 * Real.pi) x = R⁻¹ := by
  have hfr := frontier_ball_eq_image_planarCircleCurve x₀ hR
  rw [← frontier_ball x₀ hR.ne', hfr] at hx; obtain ⟨s, hs, rfl⟩ := hx
  have hccw := isRegularSimpleClosedCurve_planarCircleCurve x₀ hR
  rw [hccw.curveMeanCurvature_apply_curve, curveParamMeanCurvature_apply,
    ← hccw.curveOutwardNormal_apply_curve,
    curveOutwardNormal_planarCircleCurve x₀ hR (by
      rw [← frontier_ball x₀ hR.ne', hfr]; exact mem_image_of_mem _ hs),
    deriv_planarCircleCurve, deriv_deriv_planarCircleCurve, norm_circle_tangent hR s,
    planarCircleCurve_def, add_sub_cancel_left, inner_smul_right, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : R * Real.cos s * (-R * Real.cos s) + R * Real.sin s * (-R * Real.sin s) =
      -(R ^ 2) := by nlinarith [Real.cos_sq_add_sin_sq s]
  rw [hsq]; field_simp [hR.ne']

/-- On $S(x_0, R)$ ($R > 0$), `PaperLib.Calculus.curveOutwardNormal` for the clockwise circle also
equals $R^{-1}(x - x_0)$. -/
theorem curveOutwardNormal_planarClockwiseCircleCurve
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere x₀ R) :
    curveOutwardNormal (planarClockwiseCircleCurve x₀ R) (2 * Real.pi) x = R⁻¹ • (x - x₀) := by
  have hfr := frontier_ball_eq_image_planarCircleCurve x₀ hR
  rw [← frontier_ball x₀ hR.ne', hfr] at hx; obtain ⟨s, -, rfl⟩ := hx
  have hpt : planarCircleCurve x₀ R s = planarClockwiseCircleCurve x₀ R (-s) := by
    simp [planarClockwiseCircleCurve_def]
  rw [hpt,
    (isRegularSimpleClosedCurve_planarClockwiseCircleCurve x₀ hR).curveOutwardNormal_apply_curve,
    curveParamOutwardNormal_apply, curveParamUnitTangent_apply]
  have hσ : curveOrientationSign (planarClockwiseCircleCurve x₀ R) (2 * Real.pi) = -1 := by
    rw [curveOrientationSign_def]
    have hfun : (fun u ↦ Complex.orthonormalBasisOneI.repr.symm
          (planarClockwiseCircleCurve x₀ R u)) =
        fun u ↦ circleMap (Complex.orthonormalBasisOneI.repr.symm x₀) R (-u) := by
      ext u; rw [planarClockwiseCircleCurve_def, planarCircleCurve_eq_circleMap]
    rw [hfun]
    have hac := TauCeti.absolutelyContinuousOnInterval_circleMap
      (Complex.orthonormalBasisOneI.repr.symm x₀) R 0 (2 * Real.pi)
    have hcongr : EqOn (fun u ↦ circleMap (Complex.orthonormalBasisOneI.repr.symm x₀) R (-u))
        (fun u ↦ circleMap (Complex.orthonormalBasisOneI.repr.symm x₀) R (0 + 2 * Real.pi - u))
        (uIcc 0 (2 * Real.pi)) := fun u _ ↦ by
      simpa [add_comm, sub_eq_add_neg] using
        ((periodic_circleMap (Complex.orthonormalBasisOneI.repr.symm x₀) R) (-u)).symm
    rw [TauCeti.Contour.jordanSign_congr hcongr, hac.jordanSign_comp_sub,
      TauCeti.Contour.jordanSign_circleMap _ hR.ne']
  rw [hσ, Int.cast_neg, Int.cast_one, deriv_planarClockwiseCircleCurve, neg_neg, norm_neg,
    deriv_planarCircleCurve, norm_circle_tangent hR s, smul_neg, map_neg, map_smul, neg_one_smul,
    neg_neg, planarClockwiseCircleCurve_def, neg_neg, planarCircleCurve_def, add_sub_cancel_left]
  ext i; fin_cases i <;> simp [EuclideanSpace.curl2Dₗᵢ_apply_zero,
    EuclideanSpace.curl2Dₗᵢ_apply_one]

/-- On $S(x_0, R)$ ($R > 0$), `PaperLib.Calculus.curveMeanCurvature` for the clockwise circle also
equals $R^{-1} > 0$. -/
theorem curveMeanCurvature_planarClockwiseCircleCurve
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere x₀ R) :
    curveMeanCurvature (planarClockwiseCircleCurve x₀ R) (2 * Real.pi) x = R⁻¹ := by
  have hfr := frontier_ball_eq_image_planarCircleCurve x₀ hR
  rw [← frontier_ball x₀ hR.ne', hfr] at hx; obtain ⟨s, hs, rfl⟩ := hx
  have hmem_sp : planarClockwiseCircleCurve x₀ R (-s) ∈ Metric.sphere x₀ R := by
    rw [planarClockwiseCircleCurve_def, neg_neg, ← frontier_ball x₀ hR.ne', hfr]
    exact mem_image_of_mem _ hs
  have hcw := isRegularSimpleClosedCurve_planarClockwiseCircleCurve x₀ hR
  have hpt : planarCircleCurve x₀ R s = planarClockwiseCircleCurve x₀ R (-s) := by
    simp [planarClockwiseCircleCurve_def]
  rw [hpt, hcw.curveMeanCurvature_apply_curve, curveParamMeanCurvature_apply,
    ← hcw.curveOutwardNormal_apply_curve,
    curveOutwardNormal_planarClockwiseCircleCurve x₀ hR hmem_sp]
  have hdd_cw : deriv (deriv (planarClockwiseCircleCurve x₀ R)) (-s) =
      deriv (deriv (planarCircleCurve x₀ R)) s := by
    rw [funext (deriv_planarClockwiseCircleCurve x₀ R)]
    have hd2 : HasDerivAt (deriv (planarCircleCurve x₀ R))
        (deriv (deriv (planarCircleCurve x₀ R)) (- -s)) (- -s) := by
      rw [neg_neg]
      exact (((contDiff_planarCircleCurve x₀ R).of_le
        (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable_deriv_two s).hasDerivAt
    have hc := (HasDerivAt.scomp (-s) hd2 (hasDerivAt_neg (-s))).neg
    have hfun_eq : (fun u ↦ -deriv (planarCircleCurve x₀ R) (-u)) =
        -(deriv (planarCircleCurve x₀ R) ∘ Neg.neg) := rfl
    rw [hfun_eq, hc.deriv, neg_neg, neg_one_smul, neg_neg]
  rw [deriv_planarClockwiseCircleCurve, neg_neg, hdd_cw, norm_neg, deriv_planarCircleCurve,
    deriv_deriv_planarCircleCurve, norm_circle_tangent hR s, planarClockwiseCircleCurve_def,
    neg_neg, planarCircleCurve_def, add_sub_cancel_left, inner_smul_right, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : R * Real.cos s * (-R * Real.cos s) + R * Real.sin s * (-R * Real.sin s) =
      -(R ^ 2) := by nlinarith [Real.cos_sq_add_sin_sq s]
  rw [hsq]; field_simp [hR.ne']

end PlanarCurves

end PaperLib.Calculus
