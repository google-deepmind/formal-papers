/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RadialBowlProfile
public import PaperLib.Geometry.TranslatingSoliton.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Existence and Uniqueness of the Two-Dimensional Radial Bowl Soliton

This module constructs the canonical two-dimensional radial bowl soliton as the entire smooth graph
`PaperLib.GeometricFlow.radialBowlGraph x = PaperLib.ODE.radialBowlHeight ‖x‖` on `ℝ²` and
establishes its fundamental geometric and uniqueness properties under standard Lean axioms:

1. **Smoothness and radial gradient**: `radialBowlGraph` is `C^∞` on `ℝ²`, vanishes at the origin
   with zero gradient, and satisfies `∇ radialBowlGraph x = (radialBowlSlope ‖x‖ / ‖x‖) • x` for
   all `x ≠ 0`.
2. **Radial divergence mean curvature formula**: for any `C²` radially symmetric height function
   `b y = φ ‖y‖` on `ℝⁿ`, the graphical mean curvature at `x ≠ 0` equals
   `w'(r) / ((1 + w(r)^2) √(1 + w(r)^2)) + (n - 1) w(r) / (r √(1 + w(r)^2))` where `r = ‖x‖`
   and `w = φ'`.
3. **Entire translating soliton, strict convexity, and quadratic growth**: `radialBowlGraph` solves
   the upward vertical translating soliton equation `H_u = ⟪ν_u, e₃⟫`, is strictly convex on `ℝ²`,
   and satisfies the quadratic lower bound `‖x‖^2 / 4 ≤ radialBowlGraph x`.
4. **Global radial uniqueness**: any entire radially symmetric vertical graphical translating
   soliton vanishing at `0` coincides identically with `radialBowlGraph`.

## Main definitions

* `PaperLib.GeometricFlow.radialBowlGraph`: canonical radial 2D bowl soliton height function
  `x ↦ PaperLib.ODE.radialBowlHeight ‖x‖` on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.GeometricFlow.radialBowlGraph_zero`,
  `PaperLib.GeometricFlow.radialBowlGraph_eq_of_norm_eq`: normalization and radial symmetry.
* `PaperLib.GeometricFlow.contDiff_radialBowlGraph`: global `C^∞` smoothness on `ℝ²`.
* `PaperLib.GeometricFlow.gradient_radialBowlGraph_zero`,
  `PaperLib.GeometricFlow.gradient_radialBowlGraph_eq`: exact gradient formulas.
* `PaperLib.GeometricFlow.graphMeanCurvature_radial_of_ne`: radial divergence mean curvature
  formula.
* `PaperLib.GeometricFlow.isEntireGraphicalTranslator_radialBowlGraph`: verification of the
  entire vertical translating soliton equation.
* `PaperLib.GeometricFlow.strictConvexOn_radialBowlGraph`: global strict convexity on `ℝ²`.
* `PaperLib.GeometricFlow.radialBowlGraph_lower_quad`: quadratic lower bound.
* `PaperLib.GeometricFlow.eq_radialBowlGraph_of_radial_translator`: global uniqueness among radial
  entire vertical graphical translators vanishing at the origin.

## References

* S. J. Altschuler and L. F. Wu, *Translating surfaces of the non-parametric mean curvature
  flow with prescribed contact angle*, Calc. Var. Partial Differential Equations **2** (1994),
  101–111.
* J. Clutterbuck, O. C. Schnürer, and F. Schulze, *Stability of translating solutions to mean
  curvature flow*, Calc. Var. Partial Differential Equations **29** (2007), 281–293.
* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).

## Tags

bowl soliton, translating soliton, mean curvature flow, radial symmetry, uniqueness
-/

public section

namespace PaperLib.GeometricFlow

open Filter InnerProductSpace Set TauCeti Topology TranslatingSoliton
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Definition, symmetry, smoothness, and gradient of `radialBowlGraph` -/

/-- Canonical two-dimensional radial bowl soliton height function `u(x) = φ(‖x‖)` on `ℝ²`, where
`φ = PaperLib.ODE.radialBowlHeight`. -/
noncomputable def radialBowlGraph (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  PaperLib.ODE.radialBowlHeight ‖x‖

/-- Unfolding identity relating `radialBowlGraph` to `PaperLib.ODE.radialBowlHeight`. -/
theorem radialBowlGraph_eq_radialBowlHeight (x : EuclideanSpace ℝ (Fin 2)) :
    radialBowlGraph x = PaperLib.ODE.radialBowlHeight ‖x‖ := by
  rw [radialBowlGraph]

/-- Normalization at the origin: `radialBowlGraph 0 = 0`. -/
@[simp]
theorem radialBowlGraph_zero : radialBowlGraph 0 = 0 := by
  simp [radialBowlGraph]

/-- Radial symmetry: `radialBowlGraph x = radialBowlGraph y` whenever `‖x‖ = ‖y‖`. -/
theorem radialBowlGraph_eq_of_norm_eq {x y : EuclideanSpace ℝ (Fin 2)} (h : ‖x‖ = ‖y‖) :
    radialBowlGraph x = radialBowlGraph y := by
  simp [radialBowlGraph, h]

/-- Global `C^∞` smoothness of `radialBowlGraph` on `ℝ²`. -/
@[fun_prop]
theorem contDiff_radialBowlGraph : ContDiff ℝ ∞ radialBowlGraph := by
  obtain ⟨δ, hδ_pos, hψ_cd, hφ_eq, _⟩ := PaperLib.ODE.exists_pos_contDiffOn_radialBowlHeightEven
  have hcomp : radialBowlGraph =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ PaperLib.ODE.radialBowlHeightEven (‖x‖ ^ 2) := by
    ext x
    exact hφ_eq ‖x‖
  rw [hcomp, ← contDiffOn_univ]
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) Set.univ (Set.Ioi (-δ)) :=
    fun x _ ↦ Set.mem_Ioi.mpr (by linarith [sq_nonneg ‖x‖])
  exact hψ_cd.comp (contDiff_norm_sq ℝ).contDiffOn hmaps

/-- The gradient of `radialBowlGraph` vanishes at the origin. -/
@[simp]
theorem gradient_radialBowlGraph_zero : ∇ radialBowlGraph 0 = 0 := by
  obtain ⟨_, _, _, hφ_eq, hψ_deriv⟩ := PaperLib.ODE.exists_pos_contDiffOn_radialBowlHeightEven
  have hcomp : radialBowlGraph =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ PaperLib.ODE.radialBowlHeightEven (‖x‖ ^ 2) := by
    ext x
    exact hφ_eq ‖x‖
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) (0 : _ →L[ℝ] ℝ) 0 := by
    simpa [fderiv_norm_sq_apply] using
      (hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 2))).hasFDerivAt
  have hψ0 : HasDerivAt PaperLib.ODE.radialBowlHeightEven (1 / 4)
      (‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
    simpa using hψ_deriv
  have hfd : HasFDerivAt radialBowlGraph (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    rw [hcomp]
    exact (hψ0.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) hsq).congr_fderiv
      (by ext v; simp)
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hfd)).gradient

private lemma hasFDerivAt_radial_of_ne {n : ℕ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : ℝ → ℝ} {d : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hb_rad : b =ᶠ[𝓝 x] fun y ↦ φ ‖y‖) (hφ : HasDerivAt φ d ‖x‖) :
    HasFDerivAt b ((d / ‖x‖) • innerSL ℝ x) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := TauCeti.hasFDerivAt_norm_of_ne hx
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ ‖y‖)
      (d • (‖x‖⁻¹ • innerSL ℝ x)) x := hφ.comp_hasFDerivAt x hnorm
  refine (hcomp.congr_of_eventuallyEq hb_rad).congr_fderiv ?_
  rw [smul_smul, div_eq_mul_inv]

private lemma gradient_radial_of_ne {n : ℕ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : ℝ → ℝ} {d : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hb_rad : b =ᶠ[𝓝 x] fun y ↦ φ ‖y‖) (hφ : HasDerivAt φ d ‖x‖) :
    ∇ b x = (d / ‖x‖) • x := by
  have hfd := hasFDerivAt_radial_of_ne hx hb_rad hφ
  ext i
  rw [gradient_euclidean_apply, hfd.fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- Exact gradient of `radialBowlGraph` away from the origin:
`∇ radialBowlGraph x = (radialBowlSlope ‖x‖ / ‖x‖) • x`. -/
theorem gradient_radialBowlGraph_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∇ radialBowlGraph x = (PaperLib.ODE.radialBowlSlope ‖x‖ / ‖x‖) • x :=
  gradient_radial_of_ne hx (Eventually.of_forall fun _ ↦ rfl)
    (PaperLib.ODE.hasDerivAt_radialBowlHeight ‖x‖)

/-! ### 2. Radial divergence formula and translating soliton verification -/

/-- Exact divergence formula for the graphical mean curvature of a `C²` radially symmetric
function `b y = φ ‖y‖` at any nonzero point `x : ℝⁿ`. -/
theorem graphMeanCurvature_radial_of_ne {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ} {φ w : ℝ → ℝ} {w' : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hb_cd : ContDiffAt ℝ 2 b x)
    (hb_rad : ∀ y : EuclideanSpace ℝ (Fin n), b y = φ ‖y‖)
    (hφ : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt φ (w r) r) (hw : HasDerivAt w w' ‖x‖) :
    graphMeanCurvature b x =
      w' / ((1 + w ‖x‖ ^ 2) * √(1 + w ‖x‖ ^ 2)) +
        ((n : ℝ) - 1) * (w ‖x‖ / (‖x‖ * √(1 + w ‖x‖ ^ 2))) := by
  rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hb_cd]
  set r : ℝ := ‖x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let h : ℝ → ℝ := fun s ↦ w s / √(1 + w s ^ 2)
  let q : ℝ → ℝ := fun s ↦ h s / s
  have hev_r : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ HasDerivAt φ (w ‖y‖) ‖y‖ := by
    have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
    have hnd : ∀ᶠ y in 𝓝 x, HasDerivAt φ (w ‖y‖) ‖y‖ :=
      continuous_norm.continuousAt.tendsto.eventually hφ
    exact hne.and hnd
  have hev_coord (i : Fin n) :
      (fun y ↦ (∇ b y) i / graphAreaElement b y) =ᶠ[𝓝 x] fun y ↦ q ‖y‖ * y i := by
    filter_upwards [hev_r] with y ⟨hy_ne, hy_deriv⟩
    have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    have hgrad : ∇ b y = (w ‖y‖ / ‖y‖) • y :=
      gradient_radial_of_ne hy_ne (Eventually.of_forall hb_rad) hy_deriv
    have hnorm_grad : ‖∇ b y‖ ^ 2 = w ‖y‖ ^ 2 := by
      rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero 2 hy_norm_pos.ne')]
    have harea : graphAreaElement b y = √(1 + w ‖y‖ ^ 2) := by
      rw [graphAreaElement_apply, hnorm_grad]
    rw [harea, hgrad]
    simp only [PiLp.smul_apply, smul_eq_mul, q, h]
    ring
  have hs_pos : 0 < 1 + w r ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + w r ^ 2) := Real.sqrt_pos.mpr hs_pos
  have hsqrt_ne : √(1 + w r ^ 2) ≠ 0 := hsqrt_pos.ne'
  have hsqrt_deriv : HasDerivAt (fun s ↦ √(1 + w s ^ 2))
      ((w r * w') / √(1 + w r ^ 2)) r := by
    have h1 : HasDerivAt (fun s ↦ 1 + w s ^ 2) (2 * w r * w') r := by
      simpa [mul_assoc] using ((hw.pow 2).const_add 1).congr_deriv (by norm_num; ring)
    have h2 := (Real.hasDerivAt_sqrt hs_pos.ne').comp r h1
    refine h2.congr_deriv ?_
    field_simp [hsqrt_ne]
  have hh_deriv : HasDerivAt h (w' / ((1 + w r ^ 2) * √(1 + w r ^ 2))) r := by
    refine (hw.div hsqrt_deriv hsqrt_ne).congr_deriv ?_
    have hsq : √(1 + w r ^ 2) ^ 2 = 1 + w r ^ 2 := Real.sq_sqrt hs_pos.le
    have hne1 : 1 + w r ^ 2 ≠ 0 := hs_pos.ne'
    field_simp [hne1, hsqrt_ne]
    rw [hsq]
    ring
  set h' : ℝ := w' / ((1 + w r ^ 2) * √(1 + w r ^ 2))
  set q' : ℝ := (h' * r - h r) / r ^ 2
  have hq_deriv : HasDerivAt q q' r := by
    have hdiv := hh_deriv.fun_div (hasDerivAt_id r) hr_ne
    refine hdiv.congr_deriv ?_
    simp [q', h']
  have hq_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ q ‖y‖)
      ((q' / r) • innerSL ℝ x) x := by
    have h1 := hq_deriv.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
    refine h1.congr_fderiv ?_
    rw [smul_smul, div_eq_mul_inv]
  have hterm (i : Fin n) :
      fderiv ℝ (fun y ↦ (∇ b y) i / graphAreaElement b y) x (EuclideanSpace.single i 1) =
        q r + (q' / r) * (x i) ^ 2 := by
    let p_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) p_i x :=
      p_i.hasFDerivAt
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ q ‖y‖ * y i)
        (q r • p_i + x i • ((q' / r) • innerSL ℝ x)) x :=
      hq_fderiv.fun_mul hproj
    rw [(hmul.congr_of_eventuallyEq (hev_coord i)).fderiv]
    simp [p_i, EuclideanSpace.inner_single_right]
    ring
  calc (∑ i : Fin n,
          fderiv ℝ (fun y ↦ (∇ b y) i / graphAreaElement b y) x (EuclideanSpace.single i 1))
      = ∑ i : Fin n, (q r + (q' / r) * (x i) ^ 2) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (n : ℝ) * q r + (q' / r) * ∑ i : Fin n, (x i) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
    _ = (n : ℝ) * q r + (q' / r) * r ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq x]
    _ = h' + ((n : ℝ) - 1) * (h r / r) := by
        dsimp [q, q']
        field_simp [hr_ne]
        ring
    _ = w' / ((1 + w r ^ 2) * √(1 + w r ^ 2)) +
          ((n : ℝ) - 1) * (w r / (r * √(1 + w r ^ 2))) := by
        simp only [h', h]
        ring

private lemma continuous_gradient_of_contDiff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (∇ u) := by
  have hcd1 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by decide)
  have heq : ∇ u = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ u x) := by
    funext x
    refine ext_inner_right ℝ fun v ↦ ?_
    simp [inner_gradient_left, InnerProductSpace.toDual_symm_apply]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hcd1

private lemma continuous_graphMeanCurvature {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (graphMeanCurvature u) := by
  have hgrad : Continuous (∇ u) := continuous_gradient_of_contDiff (hu.of_le (by simp))
  have hgrad_coord (i : Fin n) : Continuous (fun x ↦ (∇ u x) i) :=
    (EuclideanSpace.proj i).continuous.comp hgrad
  have harea : Continuous (graphAreaElement u) := by
    have heq : graphAreaElement u = fun x ↦ √(1 + ‖∇ u x‖ ^ 2) := funext (graphAreaElement_apply u)
    rw [heq]
    fun_prop
  have hcd2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuous_fderiv (by decide)
  have heq_sum : graphMeanCurvature u = fun x ↦ (graphAreaElement u x)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    funext fun x ↦ graphMeanCurvature_eq_sum hu.contDiffAt
  rw [heq_sum]
  have hterm (i j : Fin n) : Continuous (fun x ↦ invGraphMetricMatrix (∇ u x) i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    have hinv : Continuous (fun x ↦ invGraphMetricMatrix (∇ u x) i j) := by
      have hden : ∀ x, 1 + ‖∇ u x‖ ^ 2 ≠ 0 := fun x ↦ by positivity
      simp_rw [invGraphMetricMatrix_apply]
      exact continuous_const.sub (((hgrad_coord i).mul (hgrad_coord j)).div
        (continuous_const.add (hgrad.norm.pow 2)) hden)
    have hhess : Continuous (fun x ↦
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      have h1 : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)) :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single i 1)).continuous.comp hcd2
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp h1
    exact hinv.mul hhess
  refine (harea.inv₀ (fun x ↦ graphAreaElement_ne_zero u x)).mul ?_
  fun_prop

private lemma inner_graphUpwardNormal_single_last {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪graphUpwardNormal u x, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ =
      (graphAreaElement u x)⁻¹ := by
  rw [EuclideanSpace.inner_single_right, graphUpwardNormal_last]
  simp

/-- `radialBowlGraph` is an entire graphical translating soliton moving upward at unit speed
`e₃ = EuclideanSpace.single (Fin.last 2) 1`. -/
theorem isEntireGraphicalTranslator_radialBowlGraph :
    IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) radialBowlGraph := by
  rw [isEntireGraphicalTranslator_iff]
  refine ⟨by simp, contDiff_radialBowlGraph, fun x ↦ ?_⟩
  have heq_ne : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ≠ 0 →
      graphMeanCurvature radialBowlGraph y =
        ⟪graphUpwardNormal radialBowlGraph y, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ := by
    intro y hy
    have hmc := graphMeanCurvature_radial_of_ne hy
      ((contDiff_radialBowlGraph.of_le (by simp)).contDiffAt)
      (fun _ ↦ rfl)
      (Eventually.of_forall fun r ↦ PaperLib.ODE.hasDerivAt_radialBowlHeight r)
      (PaperLib.ODE.hasDerivAt_radialBowlSlope_pos (norm_pos_iff.mpr hy))
    have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hgrad_sq : ‖∇ radialBowlGraph y‖ ^ 2 = PaperLib.ODE.radialBowlSlope ‖y‖ ^ 2 := by
      rw [gradient_radialBowlGraph_eq hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero 2 hy_norm_pos.ne')]
    have harea : graphAreaElement radialBowlGraph y = √(1 + PaperLib.ODE.radialBowlSlope ‖y‖ ^ 2) :=
      by rw [graphAreaElement_apply, hgrad_sq]
    rw [hmc, inner_graphUpwardNormal_single_last, harea]
    have hs_pos : 0 < 1 + PaperLib.ODE.radialBowlSlope ‖y‖ ^ 2 := by positivity
    have hsqrt_ne : √(1 + PaperLib.ODE.radialBowlSlope ‖y‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hs_pos).ne'
    have hne1 : 1 + PaperLib.ODE.radialBowlSlope ‖y‖ ^ 2 ≠ 0 := hs_pos.ne'
    have hnorm_ne : ‖y‖ ≠ 0 := hy_norm_pos.ne'
    norm_num
    field_simp [hne1, hsqrt_ne, hnorm_ne]
    ring
  rcases eq_or_ne x 0 with rfl | hx
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : e₀ ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [e₀] at this
    have htend :
        Tendsto (fun t : ℝ ↦ t • e₀) (𝓝[>] (0 : ℝ)) (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      have hcont : Continuous (fun t : ℝ ↦ t • e₀) := continuous_id.smul continuous_const
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hmc_cont : Continuous (graphMeanCurvature radialBowlGraph) :=
      continuous_graphMeanCurvature (contDiff_radialBowlGraph.of_le (by simp))
    have harea_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ⟪graphUpwardNormal radialBowlGraph y, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ) := by
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ⟪graphUpwardNormal radialBowlGraph y, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ) =
          fun y ↦ (√(1 + ‖∇ radialBowlGraph y‖ ^ 2))⁻¹ := by
        ext y
        rw [inner_graphUpwardNormal_single_last, graphAreaElement_apply]
      rw [heq]
      have hgrad_cont : Continuous (∇ radialBowlGraph) :=
        continuous_gradient_of_contDiff (contDiff_radialBowlGraph.of_le (by simp))
      refine Continuous.inv₀ (by fun_prop) fun y ↦ ?_
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have ht1 := (hmc_cont.tendsto 0).comp htend
    have ht2 := (harea_cont.tendsto 0).comp htend
    have hev : (fun t : ℝ ↦ graphMeanCurvature radialBowlGraph (t • e₀)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t ↦ ⟪graphUpwardNormal radialBowlGraph (t • e₀),
          EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact heq_ne (smul_ne_zero (mem_Ioi.mp ht).ne' he₀)
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  · exact heq_ne hx

/-! ### 3. Strict convexity and quadratic lower bound -/

private lemma strictMonoOn_radialBowlHeight_Ici :
    StrictMonoOn PaperLib.ODE.radialBowlHeight (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    PaperLib.ODE.contDiff_radialBowlHeight.continuous.continuousOn fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(PaperLib.ODE.hasDerivAt_radialBowlHeight r).deriv]
  have hr_pos : 0 < r := hr
  linarith [PaperLib.ODE.radialBowlSlope_gt_half_mul hr_pos]

private lemma strictConvexOn_radialBowlHeight :
    StrictConvexOn ℝ Set.univ PaperLib.ODE.radialBowlHeight := by
  refine strictConvexOn_of_deriv2_pos convex_univ
    PaperLib.ODE.contDiff_radialBowlHeight.continuous.continuousOn fun r _ ↦ ?_
  have hderiv : deriv PaperLib.ODE.radialBowlHeight = PaperLib.ODE.radialBowlSlope :=
    funext fun s ↦ (PaperLib.ODE.hasDerivAt_radialBowlHeight s).deriv
  change 0 < deriv (deriv PaperLib.ODE.radialBowlHeight) r
  rw [hderiv]
  exact PaperLib.ODE.deriv_radialBowlSlope_pos r

/-- Global strict convexity of `radialBowlGraph` on `ℝ²`. -/
theorem strictConvexOn_radialBowlGraph : StrictConvexOn ℝ Set.univ radialBowlGraph := by
  refine ⟨convex_univ, fun x _ y _ hxy a c ha hc hac ↦ ?_⟩
  simp only [radialBowlGraph, smul_eq_mul]
  rcases eq_or_ne ‖x‖ ‖y‖ with hnorm | hnorm
  · have hsub_pos : 0 < ‖x - y‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    have hinner : ⟪x, y⟫_ℝ < ‖x‖ ^ 2 := by
      have hsq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      rw [hnorm] at hsq ⊢
      linarith
    have hcomb_sq : ‖a • x + c • y‖ ^ 2 < ‖x‖ ^ 2 := by
      have hsq : ‖a • x + c • y‖ ^ 2 =
          a ^ 2 * ‖x‖ ^ 2 + 2 * a * c * ⟪x, y⟫_ℝ + c ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hc.le, real_inner_smul_left, real_inner_smul_right]
        ring
      have h2ac : 0 < 2 * a * c := by positivity
      calc ‖a • x + c • y‖ ^ 2
          = (a ^ 2 + c ^ 2) * ‖x‖ ^ 2 + 2 * a * c * ⟪x, y⟫_ℝ := by rw [hsq, hnorm]; ring
        _ < (a ^ 2 + c ^ 2) * ‖x‖ ^ 2 + 2 * a * c * ‖x‖ ^ 2 := by gcongr
        _ = (a + c) ^ 2 * ‖x‖ ^ 2 := by ring
        _ = ‖x‖ ^ 2 := by rw [hac, one_pow, one_mul]
    have hcomb_lt : ‖a • x + c • y‖ < ‖x‖ := by
      by_contra hge
      push Not at hge
      nlinarith [norm_nonneg x, norm_nonneg (a • x + c • y)]
    have hlt := strictMonoOn_radialBowlHeight_Ici (norm_nonneg _) (norm_nonneg _) hcomb_lt
    calc PaperLib.ODE.radialBowlHeight ‖a • x + c • y‖
        < PaperLib.ODE.radialBowlHeight ‖x‖ := hlt
      _ = (a + c) * PaperLib.ODE.radialBowlHeight ‖x‖ := by rw [hac, one_mul]
      _ = a * PaperLib.ODE.radialBowlHeight ‖x‖ + c * PaperLib.ODE.radialBowlHeight ‖y‖ := by
          rw [hnorm]; ring
  · have hle : ‖a • x + c • y‖ ≤ a * ‖x‖ + c * ‖y‖ := by
      calc ‖a • x + c • y‖ ≤ ‖a • x‖ + ‖c • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + c * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hc.le]
    have hmono := strictMonoOn_radialBowlHeight_Ici.monotoneOn
      (norm_nonneg _) (Set.mem_Ici.mpr (by positivity)) hle
    have hstrict := strictConvexOn_radialBowlHeight.2 trivial trivial hnorm ha hc hac
    simpa [smul_eq_mul] using hmono.trans_lt hstrict

/-- Quadratic lower bound `‖x‖ ^ 2 / 4 ≤ radialBowlGraph x` for all `x ∈ ℝ²`. -/
theorem radialBowlGraph_lower_quad (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 / 4 ≤ radialBowlGraph x :=
  PaperLib.ODE.radialBowlHeight_lower_quad (norm_nonneg x)

/-- Quadratic upper bound `radialBowlGraph x ≤ ‖x‖ ^ 2 / 2` for all `x ∈ ℝ²`. -/
theorem radialBowlGraph_upper_quad (x : EuclideanSpace ℝ (Fin 2)) :
    radialBowlGraph x ≤ ‖x‖ ^ 2 / 2 :=
  PaperLib.ODE.radialBowlHeight_upper_quad (norm_nonneg x)

/-! ### 4. Global uniqueness among radial vertical translators -/

/-- **Uniqueness of the radial 2D bowl soliton**: any entire radially symmetric vertical graphical
translating soliton `b : ℝ² → ℝ` vanishing at the origin equals `radialBowlGraph`. -/
theorem eq_radialBowlGraph_of_radial_translator {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb_tr : IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) b)
    (hb0 : b 0 = 0)
    (hb_rad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → b x = b y) :
    b = radialBowlGraph := by
  rw [isEntireGraphicalTranslator_iff] at hb_tr
  rcases hb_tr with ⟨_, hb_cd, hb_pde⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  let φ : ℝ → ℝ := fun r ↦ b (r • e₀)
  let w : ℝ → ℝ := deriv φ
  have hb_eq_φ : ∀ y : EuclideanSpace ℝ (Fin 2), b y = φ ‖y‖ := fun y ↦ by
    refine hb_rad y (‖y‖ • e₀) ?_
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (norm_nonneg y)]
  have hφ_even : ∀ r : ℝ, φ (-r) = φ r := fun r ↦ by
    refine hb_rad ((-r) • e₀) (r • e₀) ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  have hφ0 : φ 0 = 0 := by simp [φ, hb0]
  have hφ_cd : ContDiff ℝ ∞ φ :=
    hb_cd.comp (contDiff_id.smul contDiff_const)
  have hw_cd : ContDiff ℝ ∞ w := by
    change ContDiff ℝ ∞ (deriv^[1] φ)
    exact hφ_cd.iterate_deriv 1
  have hw_cont : ContinuousOn w (Set.Ici 0) := hw_cd.continuous.continuousOn
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (w r) r := fun r ↦
    (hφ_cd.differentiable (by decide) r).hasDerivAt
  have hw0 : w 0 = 0 := by
    have hneg : HasDerivAt (fun r : ℝ ↦ φ (-r)) (-w 0) 0 :=
      ((hφ_deriv (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by simp)
    have heq : (fun r : ℝ ↦ φ (-r)) = φ := funext hφ_even
    rw [heq] at hneg
    linarith [hneg.unique (hφ_deriv 0)]
  have hw_ode : ∀ {r : ℝ}, 0 < r → HasDerivAt w ((1 + w r ^ 2) * (1 - w r / r)) r := by
    intro r hr
    let x : EuclideanSpace ℝ (Fin 2) := r • e₀
    have hx_norm : ‖x‖ = r := by
      dsimp [x]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr.le]
    have hx_ne : x ≠ 0 := smul_ne_zero hr.ne' he₀_ne
    have hdiv := graphMeanCurvature_radial_of_ne hx_ne
      ((hb_cd.of_le (by simp)).contDiffAt) hb_eq_φ
      (Eventually.of_forall hφ_deriv)
      (hx_norm ▸ (hw_cd.differentiable (by decide) r).hasDerivAt)
    have hgrad : ∇ b x = (w r / r) • x := by
      simpa [hx_norm] using gradient_radial_of_ne hx_ne (Eventually.of_forall hb_eq_φ)
        (by rw [hx_norm]; exact hφ_deriv r)
    have hgrad_sq : ‖∇ b x‖ ^ 2 = w r ^ 2 := by
      rw [hgrad, norm_smul, Real.norm_eq_abs, hx_norm, mul_pow, sq_abs, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]
    have harea : graphAreaElement b x = √(1 + w r ^ 2) := by
      rw [graphAreaElement_apply, hgrad_sq]
    have hpde := hb_pde x
    rw [hdiv, hx_norm, inner_graphUpwardNormal_single_last, harea] at hpde
    have hs_pos : 0 < 1 + w r ^ 2 := by positivity
    have hsqrt_ne : √(1 + w r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hne1 : 1 + w r ^ 2 ≠ 0 := hs_pos.ne'
    have hderiv_val : deriv w r = (1 + w r ^ 2) * (1 - w r / r) := by
      have hpde' : deriv w r / ((1 + w r ^ 2) * √(1 + w r ^ 2)) +
          w r / (r * √(1 + w r ^ 2)) = (√(1 + w r ^ 2))⁻¹ := by
        norm_num at hpde
        simpa using hpde
      field_simp [hne1, hsqrt_ne, hr.ne'] at hpde' ⊢
      linarith
    rw [← hderiv_val]
    exact (hw_cd.differentiable (by decide) r).hasDerivAt
  have hw_eq : ∀ {r : ℝ}, 0 ≤ r → w r = PaperLib.ODE.radialBowlSlope r := fun {r} hr ↦
    PaperLib.ODE.eq_radialBowlSlope_of_hasDerivAt hw_cont hw0 hw_ode hr
  have hφ_eq : ∀ {r : ℝ}, 0 ≤ r → φ r = PaperLib.ODE.radialBowlHeight r := fun {r} hr ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hφ_deriv s) (hw_cd.continuous.intervalIntegrable 0 r)
    have hint : ∫ s in (0 : ℝ)..r, w s = ∫ s in (0 : ℝ)..r, PaperLib.ODE.radialBowlSlope s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr] at hs
      exact hw_eq hs.1
    rw [hφ0, sub_zero] at hftc
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ PaperLib.ODE.hasDerivAt_radialBowlHeight s)
      (PaperLib.ODE.contDiff_radialBowlSlope.continuous.intervalIntegrable 0 r)
    rw [PaperLib.ODE.radialBowlHeight_zero, sub_zero] at hftc2
    rw [← hftc, hint, hftc2]
  ext y
  rw [hb_eq_φ y, radialBowlGraph_eq_radialBowlHeight, hφ_eq (norm_nonneg y)]

-- Non-vacuity and sharpness witness: `radialBowlGraph` is a non-affine, strictly convex,
-- radially symmetric entire vertical translating soliton vanishing at `0` with quadratic growth.
example :
    IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) radialBowlGraph ∧
      radialBowlGraph 0 = 0 ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → radialBowlGraph x = radialBowlGraph y) ∧
      StrictConvexOn ℝ Set.univ radialBowlGraph ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 / 4 ≤ radialBowlGraph x) ∧
      ¬ IsAffineGraphFun radialBowlGraph :=
  ⟨isEntireGraphicalTranslator_radialBowlGraph,
    radialBowlGraph_zero,
    fun _ _ h ↦ radialBowlGraph_eq_of_norm_eq h,
    strictConvexOn_radialBowlGraph,
    radialBowlGraph_lower_quad,
    fun haff ↦ (not_isEntireGraphicalTranslator_vertical_of_isAffineGraphFun haff).1
      isEntireGraphicalTranslator_radialBowlGraph⟩

end PaperLib.GeometricFlow
