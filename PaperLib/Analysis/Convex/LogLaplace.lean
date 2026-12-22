/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Analysis.Convex.LegendreHessian

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Separation

/-!
# Finite Exponential Polynomials, Log-Laplace Potentials, and Legendre Rate Functions

Smooth convex analysis, Hessian coercivity, and Legendre–Fenchel duality for finite exponential
polynomials `expPoly S c x = ∑ v ∈ S, c v * Real.exp ⟪x, v⟫_ℝ`, their complexifications
`expPolyℂ S c xRe xIm`, their log-Laplace potentials
`logLaplace S c x = Real.log (expPoly S c x)`, the Legendre rate function
`logLaplaceRate S c δ`, and the dual tilting map
`logLaplaceDual S c δ = gradient (logLaplaceRate S c) δ` on finite-dimensional real inner product
spaces.

## Main declarations

* **Definitions & basic API**: `TauCeti.expPoly`, `TauCeti.expPolyℂ`, `TauCeti.logLaplace`,
  `TauCeti.logLaplaceRate`, `TauCeti.logLaplaceDual`, `TauCeti.norm_expPolyℂ_le`,
  `TauCeti.expPoly_pos`, `TauCeti.expPoly_zero`, `TauCeti.logLaplace_zero`,
  `TauCeti.exp_logLaplace`.
* **Smoothness, gradient, Hessian & strict convexity**: `TauCeti.contDiff_expPoly`,
  `TauCeti.contDiff_logLaplace`, `TauCeti.hasGradientAt_logLaplace`,
  `TauCeti.gradient_logLaplace`, `TauCeti.gradient_logLaplace_mem_convexHull`,
  `TauCeti.inner_hessianOperator_logLaplace`, `TauCeti.hessianOperator_logLaplace_apply`,
  `TauCeti.span_sub_eq_top_of_sum_smul_eq_zero`, `TauCeti.hessianOperator_logLaplace_pos`,
  `TauCeti.exists_coercive_hessianOperator_logLaplace`,
  `TauCeti.exists_coercive_hessianOperator_logLaplace_on_compact`,
  `TauCeti.det_hessianOperator_logLaplace_pos`, `TauCeti.strictConvexOn_logLaplace`,
  `TauCeti.norm_hessianOperator_logLaplace_le`, `TauCeti.exists_hasLipschitzGrad_logLaplace`.
* **Legendre rate function, dual map & Taylor/quadratic bounds**:
  `TauCeti.fenchelConjugate_logLaplace_ne_top`,
  `TauCeti.inner_sub_logLaplace_le_logLaplaceRate`, `TauCeti.logLaplaceRate_nonneg`,
  `TauCeti.range_gradient_logLaplace_eq_interior_convexHull`,
  `TauCeti.logLaplaceDual_gradient_logLaplace`, `TauCeti.gradient_logLaplace_logLaplaceDual`,
  `TauCeti.logLaplaceRate_eq_inner_sub_logLaplace`, `TauCeti.contDiffAt_top_logLaplaceDual`,
  `TauCeti.contDiffAt_logLaplaceDual`, `TauCeti.contDiffAt_top_logLaplaceRate`,
  `TauCeti.contDiffAt_logLaplaceRate`,
  `TauCeti.exists_lipschitzOnWith_logLaplaceDual_of_isCompact`,
  `TauCeti.exists_lipschitzOnWith_hessian_comp_logLaplaceDual_of_isCompact`,
  `TauCeti.exists_taylor_logLaplaceRate`, `TauCeti.exists_taylor_tiltedObjective`,
  `TauCeti.exists_tiltedObjective_quadratic_upper_bound`,
  `TauCeti.exists_logLaplaceRate_quadratic_bounds`.
* **Symmetry invariance & ray monotonicity**: `TauCeti.expPoly_map_isometry`,
  `TauCeti.logLaplace_map_isometry`, `TauCeti.gradient_logLaplace_map_isometry`,
  `TauCeti.logLaplaceRate_map_isometry`, `TauCeti.logLaplaceDual_map_isometry`,
  `TauCeti.inner_gradient_logLaplace_eq_zero_iff`, `TauCeti.inner_logLaplaceDual_eq_zero_iff`,
  `TauCeti.strictMonoOn_logLaplace_smul`, `TauCeti.strictMonoOn_expPoly_smul`.
* **Witnesses**: `TauCeti.symWalk2DSupport`, `TauCeti.symWalk2DWeight`,
  `TauCeti.expPoly_symWalk2D_smul`, `TauCeti.symWalk2D_witness`,
  `TauCeti.singletonWalk1D_not_strictConvexOn`.

## References

* Effie Papageorgiou, Bartosz Trojan, *Mass Functions and Asymptotic Behavior of Caloric
  Functions on Affine Buildings*, arXiv:2506.17042 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Definitions and basic properties -/

section Defs

/-- Finite real exponential polynomial `x ↦ ∑ v ∈ S, c v * exp ⟪x, v⟫_ℝ`. -/
def expPoly {V : Type*} [Inner ℝ V] (S : Finset V) (c : V → ℝ) (x : V) : ℝ :=
  ∑ v ∈ S, c v * Real.exp ⟪x, v⟫_ℝ

/-- Definitional unfolding of `TauCeti.expPoly`. -/
theorem expPoly_def {V : Type*} [Inner ℝ V] (S : Finset V) (c : V → ℝ) :
    expPoly S c = fun x ↦ ∑ v ∈ S, c v * Real.exp ⟪x, v⟫_ℝ := rfl

@[simp, grind =]
theorem expPoly_apply {V : Type*} [Inner ℝ V] (S : Finset V) (c : V → ℝ) (x : V) :
    expPoly S c x = ∑ v ∈ S, c v * Real.exp ⟪x, v⟫_ℝ := rfl

/-- Complexified finite exponential polynomial
`∑ v ∈ S, c v * exp (⟪xRe, v⟫_ℝ + I * ⟪xIm, v⟫_ℝ)`. -/
def expPolyℂ {V : Type*} [Inner ℝ V] (S : Finset V) (c : V → ℝ) (xRe xIm : V) : ℂ :=
  ∑ v ∈ S, (c v : ℂ) * Complex.exp ((⟪xRe, v⟫_ℝ : ℂ) + Complex.I * (⟪xIm, v⟫_ℝ : ℂ))

/-- Definitional unfolding of `TauCeti.expPolyℂ`. -/
theorem expPolyℂ_def {V : Type*} [Inner ℝ V] (S : Finset V) (c : V → ℝ) :
    expPolyℂ S c = fun xRe xIm ↦
      ∑ v ∈ S, (c v : ℂ) * Complex.exp ((⟪xRe, v⟫_ℝ : ℂ) + Complex.I * (⟪xIm, v⟫_ℝ : ℂ)) := rfl

@[simp, grind =]
theorem expPolyℂ_apply {V : Type*} [Inner ℝ V] (S : Finset V) (c : V → ℝ) (xRe xIm : V) :
    expPolyℂ S c xRe xIm =
      ∑ v ∈ S, (c v : ℂ) * Complex.exp ((⟪xRe, v⟫_ℝ : ℂ) + Complex.I * (⟪xIm, v⟫_ℝ : ℂ)) := rfl

/-- Log-Laplace potential `x ↦ log (expPoly S c x)`. -/
def logLaplace {V : Type*} [Inner ℝ V] (S : Finset V) (c : V → ℝ) (x : V) : ℝ :=
  Real.log (expPoly S c x)

/-- Definitional unfolding of `TauCeti.logLaplace`. -/
theorem logLaplace_def {V : Type*} [Inner ℝ V] (S : Finset V) (c : V → ℝ) :
    logLaplace S c = fun x ↦ Real.log (expPoly S c x) := rfl

@[simp, grind =]
theorem logLaplace_apply {V : Type*} [Inner ℝ V] (S : Finset V) (c : V → ℝ) (x : V) :
    logLaplace S c x = Real.log (expPoly S c x) := rfl

/-- Real-valued Legendre rate function `δ ↦ ((logLaplace S c)⋆ δ).toReal`. -/
def logLaplaceRate {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Finset V) (c : V → ℝ) (δ : V) : ℝ :=
  (fenchelConjugate (innerₗ V) (fun x ↦ (logLaplace S c x : EReal)) δ).toReal

/-- Definitional unfolding of `TauCeti.logLaplaceRate`. -/
theorem logLaplaceRate_def {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Finset V) (c : V → ℝ) :
    logLaplaceRate S c =
      fun δ ↦ (fenchelConjugate (innerₗ V) (fun x ↦ (logLaplace S c x : EReal)) δ).toReal := rfl

@[simp, grind =]
theorem logLaplaceRate_apply {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Finset V) (c : V → ℝ) (δ : V) :
    logLaplaceRate S c δ =
      (fenchelConjugate (innerₗ V) (fun x ↦ (logLaplace S c x : EReal)) δ).toReal := rfl

/-- Dual exponential tilting map `δ ↦ gradient (logLaplaceRate S c) δ`. -/
def logLaplaceDual {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (S : Finset V) (c : V → ℝ) (δ : V) : V :=
  gradient (logLaplaceRate S c) δ

/-- Definitional unfolding of `TauCeti.logLaplaceDual`. -/
theorem logLaplaceDual_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (S : Finset V) (c : V → ℝ) :
    logLaplaceDual S c = gradient (logLaplaceRate S c) := rfl

@[simp, grind =]
theorem logLaplaceDual_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (S : Finset V) (c : V → ℝ) (δ : V) :
    logLaplaceDual S c δ = gradient (logLaplaceRate S c) δ := rfl

end Defs

private lemma nonempty_of_sum_eq_one {α : Type*} {S : Finset α} {c : α → ℝ}
    (hc_sum : ∑ v ∈ S, c v = 1) : S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  rw [h, Finset.sum_empty] at hc_sum
  exact zero_ne_one hc_sum

section BasicNorm

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Finset V} {c : V → ℝ}

/-- Zero-imaginary-part evaluation of `expPolyℂ` coincides with `expPoly`. -/
theorem expPolyℂ_zero_im (S : Finset V) (c : V → ℝ) (x : V) :
    expPolyℂ S c x 0 = (expPoly S c x : ℂ) := by
  simp only [expPolyℂ_apply, expPoly_apply, inner_zero_left, Complex.ofReal_zero, mul_zero,
    add_zero, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_sum]

/-- Norm bound on the complexified exponential polynomial: for nonnegative weights `c` on `S`,
`‖expPolyℂ S c xRe xIm‖ ≤ expPoly S c xRe`. -/
theorem norm_expPolyℂ_le (hc_nn : ∀ v ∈ S, 0 ≤ c v) (xRe xIm : V) :
    ‖expPolyℂ S c xRe xIm‖ ≤ expPoly S c xRe := by
  rw [expPolyℂ_apply, expPoly_apply]
  calc ‖∑ v ∈ S, (c v : ℂ) * Complex.exp ((⟪xRe, v⟫_ℝ : ℂ) + Complex.I * (⟪xIm, v⟫_ℝ : ℂ))‖
      ≤ ∑ v ∈ S, ‖(c v : ℂ) * Complex.exp ((⟪xRe, v⟫_ℝ : ℂ) + Complex.I * (⟪xIm, v⟫_ℝ : ℂ))‖ :=
        norm_sum_le S _
    _ = ∑ v ∈ S, c v * Real.exp ⟪xRe, v⟫_ℝ := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn v hv), Complex.norm_exp]
        simp [Complex.add_re, Complex.mul_re]

/-- Strict positivity of `expPoly S c x` when `0 < c v` on `S` and `∑ v ∈ S, c v = 1`. -/
theorem expPoly_pos (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1) (x : V) :
    0 < expPoly S c x :=
  Finset.sum_pos (fun v hv ↦ mul_pos (hc_pos v hv) (Real.exp_pos _))
    (nonempty_of_sum_eq_one hc_sum)

/-- Normalization `expPoly S c 0 = 1` when `∑ v ∈ S, c v = 1`. -/
theorem expPoly_zero (hc_sum : ∑ v ∈ S, c v = 1) : expPoly S c 0 = 1 := by
  simpa only [expPoly_apply, inner_zero_left, Real.exp_zero, mul_one] using hc_sum

/-- Normalization `logLaplace S c 0 = 0` when `∑ v ∈ S, c v = 1`. -/
theorem logLaplace_zero (hc_sum : ∑ v ∈ S, c v = 1) : logLaplace S c 0 = 0 := by
  rw [logLaplace_apply, expPoly_zero hc_sum, Real.log_one]

/-- Exponential of `logLaplace S c x` recovers `expPoly S c x`. -/
theorem exp_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1) (x : V) :
    Real.exp (logLaplace S c x) = expPoly S c x :=
  Real.exp_log (expPoly_pos hc_pos hc_sum x)

end BasicNorm

/-! ### 2. Smoothness, gradient, Hessian quadratic form, and coercivity -/

section SmoothAndHessian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Finset V} {c : V → ℝ}

private def tiltedWeight (S : Finset V) (c : V → ℝ) (x v : V) : ℝ :=
  c v * Real.exp ⟪x, v⟫_ℝ / expPoly S c x

private lemma tiltedWeight_pos (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (x : V) {v : V} (hv : v ∈ S) : 0 < tiltedWeight S c x v :=
  div_pos (mul_pos (hc_pos v hv) (Real.exp_pos _)) (expPoly_pos hc_pos hc_sum x)

private lemma tiltedWeight_nonneg (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (x : V) {v : V} (hv : v ∈ S) : 0 ≤ tiltedWeight S c x v :=
  (tiltedWeight_pos hc_pos hc_sum x hv).le

private lemma sum_tiltedWeight (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (x : V) : ∑ v ∈ S, tiltedWeight S c x v = 1 := by
  simp only [tiltedWeight, div_eq_mul_inv, ← Finset.sum_mul, ← expPoly_apply]
  exact mul_inv_cancel₀ (expPoly_pos hc_pos hc_sum x).ne'

private lemma tiltedWeight_le_one (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (x : V) {v : V} (hv : v ∈ S) : tiltedWeight S c x v ≤ 1 := by
  rw [← sum_tiltedWeight hc_pos hc_sum x]
  exact Finset.single_le_sum (fun u hu ↦ tiltedWeight_nonneg hc_pos hc_sum x hu) hv

/-- `expPoly S c` is `C^∞` everywhere. -/
theorem contDiff_expPoly (S : Finset V) (c : V → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (expPoly S c) := by
  rw [expPoly_def]
  exact ContDiff.sum fun v _ ↦
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.inner ℝ contDiff_const))

/-- `logLaplace S c` is `C^∞` everywhere under positive weights summing to `1`. -/
theorem contDiff_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1) :
    ContDiff ℝ (⊤ : ℕ∞) (logLaplace S c) := by
  rw [logLaplace_def]
  exact (contDiff_expPoly S c).log fun x ↦ (expPoly_pos hc_pos hc_sum x).ne'

/-- `logLaplace S c` is everywhere differentiable under positive weights summing to `1`. -/
theorem differentiable_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1) :
    Differentiable ℝ (logLaplace S c) :=
  (contDiff_logLaplace hc_pos hc_sum).differentiable (by simp)

private lemma contDiffAt_two_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) (x : V) :
    ContDiffAt ℝ 2 (logLaplace S c) x :=
  ((contDiff_logLaplace hc_pos hc_sum).of_le (by norm_num)).contDiffAt

private lemma hasFDerivAt_exp_inner (v x : V) :
    HasFDerivAt (fun z : V ↦ Real.exp ⟪z, v⟫_ℝ) (Real.exp ⟪x, v⟫_ℝ • innerSL ℝ v) x := by
  have hlin : HasFDerivAt (fun z : V ↦ ⟪z, v⟫_ℝ) (innerSL ℝ v) x := by
    have heq : (fun z : V ↦ ⟪z, v⟫_ℝ) = ⇑(innerSL ℝ v) := by
      ext z; rw [innerSL_apply_apply, real_inner_comm]
    exact heq ▸ (innerSL ℝ v).hasFDerivAt
  exact (Real.hasDerivAt_exp ⟪x, v⟫_ℝ).comp_hasFDerivAt x hlin

/-- Fréchet derivative of `expPoly S c` at `x`. -/
theorem hasFDerivAt_expPoly (S : Finset V) (c : V → ℝ) (x : V) :
    HasFDerivAt (expPoly S c) (∑ v ∈ S, (c v * Real.exp ⟪x, v⟫_ℝ) • innerSL ℝ v) x := by
  rw [expPoly_def]
  have h := HasFDerivAt.sum fun v (_ : v ∈ S) ↦ (hasFDerivAt_exp_inner v x).const_mul (c v)
  simpa only [Finset.sum_fn, smul_smul] using h

/-- Fréchet derivative of `logLaplace S c` at `x`. -/
theorem hasFDerivAt_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1) (x : V) :
    HasFDerivAt (logLaplace S c)
      (∑ v ∈ S, (c v * Real.exp ⟪x, v⟫_ℝ / expPoly S c x) • innerSL ℝ v) x := by
  have hcomp := (Real.hasDerivAt_log (expPoly_pos hc_pos hc_sum x).ne').comp_hasFDerivAt x
    (hasFDerivAt_expPoly S c x)
  refine hcomp.congr_fderiv ?_
  ext u
  simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

private lemma hasFDerivAt_innerSL_gradient_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) [CompleteSpace V] (x : V) :
    HasFDerivAt (logLaplace S c) (innerSL ℝ (gradient (logLaplace S c) x)) x := by
  have hd := (differentiable_logLaplace hc_pos hc_sum x).hasGradientAt.hasFDerivAt
  refine hd.congr_fderiv ?_
  ext u; rfl

private lemma hasFDerivAt_tiltedWeight (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    [CompleteSpace V] (x v : V) :
    HasFDerivAt (fun z ↦ tiltedWeight S c z v)
      (tiltedWeight S c x v • innerSL ℝ (v - gradient (logLaplace S c) x)) x := by
  have h_eq : ∀ z, tiltedWeight S c z v = Real.exp (⟪z, v⟫_ℝ - logLaplace S c z) * c v :=
    fun z ↦ by rw [Real.exp_sub, exp_logLaplace hc_pos hc_sum, tiltedWeight]; ring
  have hinner : HasFDerivAt (fun z : V ↦ ⟪z, v⟫_ℝ - logLaplace S c z)
      (innerSL ℝ (v - gradient (logLaplace S c) x)) x := by
    have hv : HasFDerivAt (fun z : V ↦ ⟪z, v⟫_ℝ) (innerSL ℝ v) x := by
      have heq : (fun z : V ↦ ⟪z, v⟫_ℝ) = ⇑(innerSL ℝ v) := by
        ext z; rw [innerSL_apply_apply, real_inner_comm]
      exact heq ▸ (innerSL ℝ v).hasFDerivAt
    have hsub := hv.fun_sub (hasFDerivAt_innerSL_gradient_logLaplace hc_pos hc_sum x)
    rwa [← map_sub] at hsub
  have hexp := ((Real.hasDerivAt_exp _).comp_hasFDerivAt x hinner).mul_const (c v)
  have hval : Real.exp (⟪x, v⟫_ℝ - logLaplace S c x) * c v = tiltedWeight S c x v :=
    (h_eq x).symm
  refine (hexp.congr_of_eventuallyEq (Eventually.of_forall h_eq)).congr_fderiv ?_
  ext u
  simp only [smul_apply, smul_eq_mul]
  linear_combination ((innerSL ℝ) (v - gradient (logLaplace S c) x) u) * hval

section Complete

variable [CompleteSpace V]

/-- Gradient of `logLaplace S c` at `x` as the tilted expectation. -/
theorem hasGradientAt_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (x : V) :
    HasGradientAt (logLaplace S c)
      (∑ v ∈ S, (c v * Real.exp ⟪x, v⟫_ℝ / expPoly S c x) • v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_logLaplace hc_pos hc_sum x).congr_fderiv ?_
  ext u
  simp only [toDual_apply_apply, sum_inner, real_inner_smul_left, sum_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]

/-- Explicit formula for `gradient (logLaplace S c) x`. -/
theorem gradient_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1) (x : V) :
    gradient (logLaplace S c) x = ∑ v ∈ S, (c v * Real.exp ⟪x, v⟫_ℝ / expPoly S c x) • v :=
  (hasGradientAt_logLaplace hc_pos hc_sum x).gradient

/-- Every gradient value `gradient (logLaplace S c) x` lies in `convexHull ℝ (S : Set V)`. -/
theorem gradient_logLaplace_mem_convexHull (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) (x : V) :
    gradient (logLaplace S c) x ∈ convexHull ℝ (S : Set V) := by
  have hcm := S.centerMass_id_mem_convexHull (fun v hv ↦ tiltedWeight_nonneg hc_pos hc_sum x hv)
    (by rw [sum_tiltedWeight hc_pos hc_sum x]; exact one_pos)
  rw [Finset.centerMass, sum_tiltedWeight hc_pos hc_sum x, inv_one, one_smul] at hcm
  simpa only [id_eq, tiltedWeight, ← gradient_logLaplace hc_pos hc_sum x] using hcm

private lemma hasFDerivAt_gradient_logLaplace_explicit (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) (x : V) :
    HasFDerivAt (gradient (logLaplace S c))
      (∑ v ∈ S,
        (tiltedWeight S c x v • innerSL ℝ (v - gradient (logLaplace S c) x)).smulRight v) x := by
  have hsum : HasFDerivAt (fun z ↦ ∑ v ∈ S, tiltedWeight S c z v • v)
      (∑ v ∈ S,
        (tiltedWeight S c x v • innerSL ℝ (v - gradient (logLaplace S c) x)).smulRight v) x := by
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun v (_ : v ∈ S) ↦
      (hasFDerivAt_tiltedWeight hc_pos hc_sum x v).smul_const v
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall (gradient_logLaplace hc_pos hc_sum))

/-- Bilinear covariance formula for `⟪hessianOperator (logLaplace S c) x u, w⟫_ℝ`. -/
theorem inner_hessianOperator_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) (x u w : V) :
    ⟪hessianOperator (logLaplace S c) x u, w⟫_ℝ =
      (∑ v ∈ S, (c v * Real.exp ⟪x, v⟫_ℝ / expPoly S c x) * ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ) -
        (∑ v ∈ S, (c v * Real.exp ⟪x, v⟫_ℝ / expPoly S c x) * ⟪u, v⟫_ℝ) *
          (∑ v ∈ S, (c v * Real.exp ⟪x, v⟫_ℝ / expPoly S c x) * ⟪w, v⟫_ℝ) := by
  rw [← fderiv_gradient, (hasFDerivAt_gradient_logLaplace_explicit hc_pos hc_sum x).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, sum_inner, real_inner_smul_left]
  have hm : ⟪gradient (logLaplace S c) x, u⟫_ℝ =
      ∑ v ∈ S, tiltedWeight S c x v * ⟪u, v⟫_ℝ := by
    rw [gradient_logLaplace hc_pos hc_sum, sum_inner]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm v u]
    rfl
  calc ∑ v ∈ S, tiltedWeight S c x v * ⟪v - gradient (logLaplace S c) x, u⟫_ℝ * ⟪v, w⟫_ℝ
      = ∑ v ∈ S, (tiltedWeight S c x v * ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ -
          (∑ v' ∈ S, tiltedWeight S c x v' * ⟪u, v'⟫_ℝ) *
            (tiltedWeight S c x v * ⟪w, v⟫_ℝ)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [inner_sub_left, hm, real_inner_comm v u, real_inner_comm v w]
        ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl

/-- Quadratic form of the Hessian operator of `logLaplace S c`. -/
theorem hessianOperator_logLaplace_apply (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) (x u : V) :
    ⟪hessianOperator (logLaplace S c) x u, u⟫_ℝ =
      (1 / 2 : ℝ) * ∑ v ∈ S, ∑ v' ∈ S,
        (c v * Real.exp ⟪x, v⟫_ℝ / expPoly S c x) *
          (c v' * Real.exp ⟪x, v'⟫_ℝ / expPoly S c x) * ⟪u, v - v'⟫_ℝ ^ 2 := by
  set w := tiltedWeight S c x
  have hw : ∑ v ∈ S, w v = 1 := sum_tiltedWeight hc_pos hc_sum x
  have hsum : ∑ v ∈ S, ∑ v' ∈ S, w v * w v' * ⟪u, v - v'⟫_ℝ ^ 2 =
      2 * (∑ v ∈ S, w v * ⟪u, v⟫_ℝ ^ 2) - 2 * (∑ v ∈ S, w v * ⟪u, v⟫_ℝ) ^ 2 := by
    calc ∑ v ∈ S, ∑ v' ∈ S, w v * w v' * ⟪u, v - v'⟫_ℝ ^ 2
        = ∑ v ∈ S, ∑ v' ∈ S, (w v' * (w v * ⟪u, v⟫_ℝ ^ 2) + w v * (w v' * ⟪u, v'⟫_ℝ ^ 2) -
            2 * ((w v * ⟪u, v⟫_ℝ) * (w v' * ⟪u, v'⟫_ℝ))) :=
          Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun v' _ ↦ by
            rw [inner_sub_right]; ring
      _ = (∑ v ∈ S, (∑ v' ∈ S, w v') * (w v * ⟪u, v⟫_ℝ ^ 2)) +
            (∑ v ∈ S, w v * (∑ v' ∈ S, w v' * ⟪u, v'⟫_ℝ ^ 2)) -
            2 * ((∑ v ∈ S, w v * ⟪u, v⟫_ℝ) * (∑ v' ∈ S, w v' * ⟪u, v'⟫_ℝ)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
      _ = 2 * (∑ v ∈ S, w v * ⟪u, v⟫_ℝ ^ 2) - 2 * (∑ v ∈ S, w v * ⟪u, v⟫_ℝ) ^ 2 := by
          rw [← Finset.sum_mul]; simp only [hw, one_mul, sq]; ring
  rw [inner_hessianOperator_logLaplace hc_pos hc_sum x u u]
  change (∑ v ∈ S, w v * ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ) -
      (∑ v ∈ S, w v * ⟪u, v⟫_ℝ) * (∑ v ∈ S, w v * ⟪u, v⟫_ℝ) =
    (1 / 2 : ℝ) * ∑ v ∈ S, ∑ v' ∈ S, w v * w v' * ⟪u, v - v'⟫_ℝ ^ 2
  rw [hsum, show (∑ v ∈ S, w v * ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ) = ∑ v ∈ S, w v * ⟪u, v⟫_ℝ ^ 2 from
    Finset.sum_congr rfl fun v _ ↦ by ring]
  ring

/-- Nonnegativity of the Hessian quadratic form of `logLaplace S c`. -/
theorem hessianOperator_logLaplace_nonneg (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) (x u : V) :
    0 ≤ ⟪hessianOperator (logLaplace S c) x u, u⟫_ℝ := by
  rw [hessianOperator_logLaplace_apply hc_pos hc_sum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v hv ↦ Finset.sum_nonneg fun v' hv' ↦
    mul_nonneg (mul_nonneg (tiltedWeight_nonneg hc_pos hc_sum x hv)
      (tiltedWeight_nonneg hc_pos hc_sum x hv')) (sq_nonneg _))

/-- Global convexity of `logLaplace S c` on `Set.univ`. -/
theorem convexOn_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1) :
    ConvexOn ℝ univ (logLaplace S c) :=
  convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun y _ ↦ differentiable_logLaplace hc_pos hc_sum y)
    (fun y _ ↦ (contDiffAt_two_logLaplace hc_pos hc_sum y).hasStrictFDerivAt_gradient.hasFDerivAt)
    fun y _ u ↦ hessianOperator_logLaplace_nonneg hc_pos hc_sum y u

/-- Uniform upper bound on the operator norm of `hessianOperator (logLaplace S c) x`. -/
theorem norm_hessianOperator_logLaplace_le (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) (x : V) :
    ‖hessianOperator (logLaplace S c) x‖ ≤ 2 * ∑ v ∈ S, ‖v‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) fun u ↦ ?_
  set H := hessianOperator (logLaplace S c) x
  rcases eq_or_ne (H u) 0 with h0 | hne
  · rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (norm_nonneg u)
  have h1 : ∑ v ∈ S, tiltedWeight S c x v * ⟪u, v⟫_ℝ * ⟪H u, v⟫_ℝ ≤
      (∑ v ∈ S, ‖v‖ ^ 2) * ‖u‖ * ‖H u‖ := by
    calc ∑ v ∈ S, tiltedWeight S c x v * ⟪u, v⟫_ℝ * ⟪H u, v⟫_ℝ
        ≤ ∑ v ∈ S, 1 * (‖u‖ * ‖v‖) * (‖H u‖ * ‖v‖) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hw := tiltedWeight_le_one hc_pos hc_sum x hv
          have hw0 := tiltedWeight_nonneg hc_pos hc_sum x hv
          have habs : tiltedWeight S c x v * ⟪u, v⟫_ℝ * ⟪H u, v⟫_ℝ ≤
              tiltedWeight S c x v * |⟪u, v⟫_ℝ| * |⟪H u, v⟫_ℝ| := by
            have := le_abs_self (⟪u, v⟫_ℝ * ⟪H u, v⟫_ℝ); rw [abs_mul] at this; nlinarith
          have h12 : tiltedWeight S c x v * |⟪u, v⟫_ℝ| ≤ 1 * (‖u‖ * ‖v‖) :=
            mul_le_mul hw (abs_real_inner_le_norm u v) (abs_nonneg _) zero_le_one
          exact habs.trans (mul_le_mul h12 (abs_real_inner_le_norm (H u) v) (abs_nonneg _)
            (by positivity))
      _ = (∑ v ∈ S, ‖v‖ ^ 2) * ‖u‖ * ‖H u‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hmu_bound : ∀ z : V, |∑ v ∈ S, tiltedWeight S c x v * ⟪z, v⟫_ℝ| ≤
      (∑ v ∈ S, tiltedWeight S c x v * ‖v‖) * ‖z‖ := fun z ↦ by
    calc |∑ v ∈ S, tiltedWeight S c x v * ⟪z, v⟫_ℝ|
        ≤ ∑ v ∈ S, |tiltedWeight S c x v * ⟪z, v⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ S, tiltedWeight S c x v * (‖z‖ * ‖v‖) := Finset.sum_le_sum fun v hv ↦ by
            rw [abs_mul, abs_of_nonneg (tiltedWeight_nonneg hc_pos hc_sum x hv)]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v)
              (tiltedWeight_nonneg hc_pos hc_sum x hv)
      _ = (∑ v ∈ S, tiltedWeight S c x v * ‖v‖) * ‖z‖ := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hsq_le : (∑ v ∈ S, tiltedWeight S c x v * ‖v‖) ^ 2 ≤ ∑ v ∈ S, ‖v‖ ^ 2 := by
    have hconv_sq : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) := Even.convexOn_pow ⟨1, rfl⟩
    have hj := hconv_sq.map_sum_le (t := S) (w := tiltedWeight S c x) (p := fun v ↦ ‖v‖)
      (fun v hv ↦ tiltedWeight_nonneg hc_pos hc_sum x hv) (sum_tiltedWeight hc_pos hc_sum x)
      (fun _ _ ↦ mem_univ _)
    simp only [smul_eq_mul] at hj
    exact hj.trans (Finset.sum_le_sum fun v hv ↦ by
      nlinarith [tiltedWeight_le_one hc_pos hc_sum x hv, sq_nonneg ‖v‖])
  have h2_bound : -(∑ v ∈ S, tiltedWeight S c x v * ⟪u, v⟫_ℝ) *
        (∑ v ∈ S, tiltedWeight S c x v * ⟪H u, v⟫_ℝ) ≤
      (∑ v ∈ S, ‖v‖ ^ 2) * ‖u‖ * ‖H u‖ := by
    have hsum_nn : 0 ≤ ∑ v ∈ S, tiltedWeight S c x v * ‖v‖ := Finset.sum_nonneg fun v hv ↦
      mul_nonneg (tiltedWeight_nonneg hc_pos hc_sum x hv) (norm_nonneg v)
    calc -(∑ v ∈ S, tiltedWeight S c x v * ⟪u, v⟫_ℝ) *
          (∑ v ∈ S, tiltedWeight S c x v * ⟪H u, v⟫_ℝ)
        ≤ |∑ v ∈ S, tiltedWeight S c x v * ⟪u, v⟫_ℝ| *
            |∑ v ∈ S, tiltedWeight S c x v * ⟪H u, v⟫_ℝ| := by
          simpa only [abs_mul, abs_neg] using le_abs_self
            (-(∑ v ∈ S, tiltedWeight S c x v * ⟪u, v⟫_ℝ) *
              (∑ v ∈ S, tiltedWeight S c x v * ⟪H u, v⟫_ℝ))
      _ ≤ ((∑ v ∈ S, tiltedWeight S c x v * ‖v‖) * ‖u‖) *
            ((∑ v ∈ S, tiltedWeight S c x v * ‖v‖) * ‖H u‖) :=
          mul_le_mul (hmu_bound u) (hmu_bound (H u)) (abs_nonneg _)
            (mul_nonneg hsum_nn (norm_nonneg u))
      _ = (∑ v ∈ S, tiltedWeight S c x v * ‖v‖) ^ 2 * ‖u‖ * ‖H u‖ := by ring
      _ ≤ (∑ v ∈ S, ‖v‖ ^ 2) * ‖u‖ * ‖H u‖ := by gcongr
  have hinner := inner_hessianOperator_logLaplace hc_pos hc_sum x u (H u)
  have hsq : ‖H u‖ ^ 2 ≤ (2 * ∑ v ∈ S, ‖v‖ ^ 2) * ‖u‖ * ‖H u‖ := by
    rw [← real_inner_self_eq_norm_sq, show H u = hessianOperator (logLaplace S c) x u from rfl,
      hinner]
    change (∑ v ∈ S, tiltedWeight S c x v * ⟪u, v⟫_ℝ * ⟪H u, v⟫_ℝ) -
      (∑ v ∈ S, tiltedWeight S c x v * ⟪u, v⟫_ℝ) *
        (∑ v ∈ S, tiltedWeight S c x v * ⟪H u, v⟫_ℝ) ≤ _
    linarith
  have hnorm_pos : 0 < ‖H u‖ := norm_pos_iff.mpr hne
  nlinarith

/-- `logLaplace S c` has globally `L`-Lipschitz gradient for some `L > 0`. -/
theorem exists_hasLipschitzGrad_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) :
    ∃ L > 0, HasLipschitzGrad L (logLaplace S c) (gradient (logLaplace S c)) := by
  let L₀ : ℝ := 2 * (∑ v ∈ S, ‖v‖ ^ 2) + 1
  have hL₀_pos : 0 < L₀ := add_pos_of_nonneg_of_pos
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) one_pos
  have hLip : LipschitzWith L₀.toNNReal (gradient (logLaplace S c)) := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      (fun x ↦
        (contDiffAt_two_logLaplace hc_pos hc_sum x).hasStrictFDerivAt_gradient.differentiableAt)
      fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L₀ hL₀_pos.le, fderiv_gradient]
    have hle := norm_hessianOperator_logLaplace_le hc_pos hc_sum x
    dsimp only [L₀]; linarith
  refine ⟨L₀, hL₀_pos, hL₀_pos.le, fun x ↦
    hasFDerivAt_innerSL_gradient_logLaplace hc_pos hc_sum x, fun x y ↦ ?_⟩
  simpa only [dist_eq_norm, Real.coe_toNNReal L₀ hL₀_pos.le] using hLip.dist_le_mul x y

end Complete

/-! ### 3. Spanning criteria, coercivity, and strict convexity -/

/-- If `∑ v ∈ S, c v = 1`, `∑ v ∈ S, c v • v = 0`, and `S` spans `V`, then the pairwise differences
`{v - v' | v, v' ∈ S}` also span `V`. -/
theorem span_sub_eq_top_of_sum_smul_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Finset E} {c : E → ℝ} (hc_sum : ∑ v ∈ S, c v = 1) (h0 : ∑ v ∈ S, c v • v = 0)
    (hS : Submodule.span ℝ (S : Set E) = ⊤) :
    Submodule.span ℝ {u : E | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤ := by
  rw [eq_top_iff, ← hS, Submodule.span_le]
  intro v₀ hv₀
  have hneg : -v₀ ∈ Submodule.span ℝ {u : E | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} := by
    have heq : ∑ v ∈ S, c v • (v - v₀) = -v₀ := by
      simp only [smul_sub, Finset.sum_sub_distrib, h0, ← Finset.sum_smul, hc_sum, one_smul,
        zero_sub]
    rw [← heq]
    exact Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨v, hv, v₀, hv₀, rfl⟩)
  simpa using Submodule.neg_mem _ hneg

/-- Equivalence between `Submodule.span ℝ {u | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤` and
`affineSpan ℝ (S : Set V) = ⊤` for nonempty `S`. -/
theorem span_sub_eq_top_iff_affineSpan_eq_top {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Finset E} (hSne : S.Nonempty) :
    Submodule.span ℝ {u : E | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤ ↔
      affineSpan ℝ (S : Set E) = ⊤ := by
  have hvec : Submodule.span ℝ {u : E | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} =
      vectorSpan ℝ (S : Set E) := by
    rw [vectorSpan_def]
    congr 1; ext u; simp [Set.mem_vsub, eq_comm]
  rw [hvec, AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E
    (Finset.coe_nonempty.mpr hSne)]

variable [FiniteDimensional ℝ V]

/-- Directional separation characterization of
`Submodule.span ℝ {u | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤`. -/
theorem span_sub_eq_top_iff_forall_inner_sub {S : Finset V} :
    Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤ ↔
      ∀ u : V, u ≠ 0 → ∃ v ∈ S, ∃ v' ∈ S, ⟪u, v - v'⟫_ℝ ≠ 0 := by
  constructor
  · intro hspan u hu
    by_contra! h0
    have horth : u ∈ (Submodule.span ℝ {w : V | ∃ v ∈ S, ∃ v' ∈ S, w = v - v'})ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro w hw
      refine Submodule.span_induction ?_ (inner_zero_right u)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
      rintro _ ⟨v, hv, v', hv', rfl⟩
      exact h0 v hv v' hv'
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact hu horth
  · intro hsep
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro u hu
    by_contra hu0
    obtain ⟨v, hv, v', hv', hne⟩ := hsep u hu0
    exact hne ((Submodule.mem_orthogonal' _ u).mp hu (v - v')
      (Submodule.subset_span ⟨v, hv, v', hv', rfl⟩))

/-- Strict positivity of `⟪hessianOperator (logLaplace S c) x u, u⟫_ℝ` for `u ≠ 0`. -/
theorem hessianOperator_logLaplace_pos (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    (x : V) {u : V} (hu : u ≠ 0) :
    0 < ⟪hessianOperator (logLaplace S c) x u, u⟫_ℝ := by
  obtain ⟨v₀, hv₀, v₁, hv₁, hne⟩ := span_sub_eq_top_iff_forall_inner_sub.mp hspan u hu
  rw [hessianOperator_logLaplace_apply hc_pos hc_sum]
  refine mul_pos (by positivity) (Finset.sum_pos'
    (fun v hv ↦ Finset.sum_nonneg fun v' hv' ↦
      mul_nonneg (mul_nonneg (tiltedWeight_nonneg hc_pos hc_sum x hv)
        (tiltedWeight_nonneg hc_pos hc_sum x hv')) (sq_nonneg _))
    ⟨v₀, hv₀, Finset.sum_pos'
      (fun v' hv' ↦ mul_nonneg (mul_nonneg (tiltedWeight_nonneg hc_pos hc_sum x hv₀)
        (tiltedWeight_nonneg hc_pos hc_sum x hv')) (sq_nonneg _))
      ⟨v₁, hv₁, mul_pos (mul_pos (tiltedWeight_pos hc_pos hc_sum x hv₀)
        (tiltedWeight_pos hc_pos hc_sum x hv₁)) (sq_pos_of_ne_zero hne)⟩⟩)

private lemma isPositive_hessianOperator_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) (x : V) :
    (hessianOperator (logLaplace S c) x : V →ₗ[ℝ] V).IsPositive :=
  (convexOn_logLaplace hc_pos hc_sum).isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Eventually.of_forall fun y ↦ differentiable_logLaplace hc_pos hc_sum y)
    (contDiffAt_two_logLaplace hc_pos hc_sum x).hasStrictFDerivAt_gradient.hasFDerivAt

private lemma ker_hessianOperator_logLaplace_eq_bot (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤) (x : V) :
    LinearMap.ker (hessianOperator (logLaplace S c) x : V →ₗ[ℝ] V) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro u hu
  by_contra hu0
  have hpos := hessianOperator_logLaplace_pos hc_pos hc_sum hspan x hu0
  have hHu : hessianOperator (logLaplace S c) x u = 0 := hu
  rw [hHu, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Pointwise coercivity of `hessianOperator (logLaplace S c) x`. -/
theorem exists_coercive_hessianOperator_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤) (x : V) :
    ∃ m > 0, ∀ u : V, m * ‖u‖ ^ 2 ≤ ⟪hessianOperator (logLaplace S c) x u, u⟫_ℝ := by
  simpa using
    (isPositive_hessianOperator_logLaplace hc_pos hc_sum x).exists_pos_mul_norm_sq_le_re_inner
      (ker_hessianOperator_logLaplace_eq_bot hc_pos hc_sum hspan x)

/-- Uniform coercivity of `hessianOperator (logLaplace S c) x` over any compact set `K : Set V`. -/
theorem exists_coercive_hessianOperator_logLaplace_on_compact (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {K : Set V} (hK : IsCompact K) :
    ∃ m > 0, ∀ x ∈ K, ∀ u : V, m * ‖u‖ ^ 2 ≤ ⟪hessianOperator (logLaplace S c) x u, u⟫_ℝ := by
  have hcd2 : ContDiffOn ℝ 2 (logLaplace S c) univ :=
    ((contDiff_logLaplace hc_pos hc_sum).of_le (by simp)).contDiffOn
  obtain ⟨m, hm, hle⟩ := Convex.exists_hessian_coercive_on_compact isOpen_univ hcd2
    (fun z _ u hu ↦ by
      rw [← inner_hessianOperator_left]
      exact hessianOperator_logLaplace_pos hc_pos hc_sum hspan z hu)
    hK (subset_univ K)
  exact ⟨m, hm, fun x hx u ↦ by rw [inner_hessianOperator_left]; exact hle x hx u⟩

/-- Strict positivity of `(hessianOperator (logLaplace S c) x).det`. -/
theorem det_hessianOperator_logLaplace_pos (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤) (x : V) :
    0 < (hessianOperator (logLaplace S c) x).det :=
  (isPositive_hessianOperator_logLaplace hc_pos hc_sum x).det_pos
    (ker_hessianOperator_logLaplace_eq_bot hc_pos hc_sum hspan x)

/-- Strict convexity of `logLaplace S c` on `Set.univ`. -/
theorem strictConvexOn_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤) :
    StrictConvexOn ℝ univ (logLaplace S c) :=
  Convex.strictConvexOn_of_hessian_pos isOpen_univ convex_univ
    ((contDiff_logLaplace hc_pos hc_sum).of_le (by simp)).contDiffOn
    fun z _ u hu ↦ by
      rw [← inner_hessianOperator_left]
      exact hessianOperator_logLaplace_pos hc_pos hc_sum hspan z hu

end SmoothAndHessian

/-! ### 4. Legendre rate function, dual map, Taylor expansion, and quadratic bounds -/

section RateAndDual

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Finset V} {c : V → ℝ}

/-- Every `δ ∈ convexHull ℝ (S : Set V)` lies in the effective domain of the conjugate of
`logLaplace S c`. -/
theorem fenchelConjugate_logLaplace_ne_top (hc_pos : ∀ v ∈ S, 0 < c v)
    {δ : V} (hδ : δ ∈ convexHull ℝ (S : Set V)) :
    fenchelConjugate (innerₗ V) (fun x ↦ (logLaplace S c x : EReal)) δ ≠ ⊤ := by
  rw [Finset.convexHull_eq] at hδ
  obtain ⟨w, hw0, hw1, hcm⟩ := hδ
  have hδ_eq : δ = ∑ v ∈ S, w v • v := by
    simpa [Finset.centerMass, hw1, inv_one, one_smul] using hcm.symm
  let B : ℝ := -∑ v ∈ S, w v * Real.log (c v)
  refine ne_top_of_le_ne_top (EReal.coe_ne_top B) (fenchelConjugate_le (innerₗ V) fun u ↦ ?_)
  simp only [innerₗ_apply_apply]
  refine EReal.coe_le_coe_iff.mpr ?_
  have hpt : ∀ v ∈ S, w v * (Real.log (c v) + ⟪u, v⟫_ℝ) ≤ w v * logLaplace S c u := fun v hv ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hw0 v hv)
    have hterm_le : c v * Real.exp ⟪u, v⟫_ℝ ≤ expPoly S c u := by
      rw [expPoly_apply]
      exact Finset.single_le_sum (fun v' hv' ↦ mul_nonneg (hc_pos v' hv').le (Real.exp_pos _).le) hv
    have hlog := Real.log_le_log (mul_pos (hc_pos v hv) (Real.exp_pos _)) hterm_le
    rw [Real.log_mul (hc_pos v hv).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    rwa [logLaplace_apply]
  have hsum := Finset.sum_le_sum hpt
  have hRHS : ∑ v ∈ S, w v * logLaplace S c u = logLaplace S c u := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have hLHS : ∑ v ∈ S, w v * (Real.log (c v) + ⟪u, v⟫_ℝ) = -B + ⟪u, δ⟫_ℝ := by
    rw [hδ_eq, inner_sum]
    simp only [B, real_inner_smul_right, mul_add, Finset.sum_add_distrib]
    ring
  linarith

/-- Variational lower bound `⟪u, δ⟫_ℝ - logLaplace S c u ≤ logLaplaceRate S c δ` on
`convexHull ℝ (S : Set V)`. -/
theorem inner_sub_logLaplace_le_logLaplaceRate (hc_pos : ∀ v ∈ S, 0 < c v)
    {δ : V} (hδ : δ ∈ convexHull ℝ (S : Set V)) (u : V) :
    ⟪u, δ⟫_ℝ - logLaplace S c u ≤ logLaplaceRate S c δ := by
  have hfy := inner_le_add_toReal_fenchelConjugate (fenchelConjugate_logLaplace_ne_top hc_pos hδ) u
  rw [logLaplaceRate_apply]; linarith

/-- Nonnegativity of `logLaplaceRate S c` on `convexHull ℝ (S : Set V)`. -/
theorem logLaplaceRate_nonneg (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    {δ : V} (hδ : δ ∈ convexHull ℝ (S : Set V)) : 0 ≤ logLaplaceRate S c δ := by
  have h := inner_sub_logLaplace_le_logLaplaceRate hc_pos hδ 0
  rwa [inner_zero_left, logLaplace_zero hc_sum, sub_zero] at h

variable [FiniteDimensional ℝ V]

/-- Under the spanning condition, `Set.range (gradient (logLaplace S c))` equals
`interior (convexHull ℝ (S : Set V))`. -/
theorem range_gradient_logLaplace_eq_interior_convexHull (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤) :
    range (gradient (logLaplace S c)) = interior (convexHull ℝ (S : Set V)) := by
  have hsc := strictConvexOn_logLaplace hc_pos hc_sum hspan
  have hdiff := differentiable_logLaplace hc_pos hc_sum
  apply Subset.antisymm
  · exact interior_maximal (range_subset_iff.mpr (gradient_logLaplace_mem_convexHull hc_pos hc_sum))
      (hsc.isOpen_range_gradient hdiff)
  · rw [hsc.range_gradient_eq_interior_effectiveDomain hdiff]
    exact interior_mono fun _ hδ ↦ fenchelConjugate_logLaplace_ne_top hc_pos hδ

/-- Left Legendre gradient inversion: `logLaplaceDual S c (gradient (logLaplace S c) x) = x`. -/
theorem logLaplaceDual_gradient_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤) (x : V) :
    logLaplaceDual S c (gradient (logLaplace S c) x) = x := by
  rw [logLaplaceDual_apply, logLaplaceRate_def]
  exact (strictConvexOn_logLaplace hc_pos hc_sum hspan).gradient_fenchelConjugate_gradient
    (differentiable_logLaplace hc_pos hc_sum) x

/-- Right Legendre gradient inversion on `interior (convexHull ℝ (S : Set V))`. -/
theorem gradient_logLaplace_logLaplaceDual (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {δ : V} (hδ : δ ∈ interior (convexHull ℝ (S : Set V))) :
    gradient (logLaplace S c) (logLaplaceDual S c δ) = δ := by
  rw [← range_gradient_logLaplace_eq_interior_convexHull hc_pos hc_sum hspan] at hδ
  rw [logLaplaceDual_apply, logLaplaceRate_def]
  exact (strictConvexOn_logLaplace hc_pos hc_sum hspan).gradient_gradient_fenchelConjugate
    (differentiable_logLaplace hc_pos hc_sum) hδ

/-- Legendre attainment identity on `interior (convexHull ℝ (S : Set V))`. -/
theorem logLaplaceRate_eq_inner_sub_logLaplace (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {δ : V} (hδ : δ ∈ interior (convexHull ℝ (S : Set V))) :
    logLaplaceRate S c δ =
      ⟪logLaplaceDual S c δ, δ⟫_ℝ - logLaplace S c (logLaplaceDual S c δ) := by
  have hgrad := gradient_logLaplace_logLaplaceDual hc_pos hc_sum hspan hδ
  have hfd := hasFDerivAt_innerSL_gradient_logLaplace hc_pos hc_sum (logLaplaceDual S c δ)
  have hid := toReal_fenchelConjugate_coe_grad (convexOn_logLaplace hc_pos hc_sum) hfd
  rw [hgrad] at hid
  rwa [logLaplaceRate_apply]

/-- Pointwise `C^∞` smoothness of `logLaplaceDual S c` on `interior (convexHull ℝ (S : Set V))`. -/
theorem contDiffAt_top_logLaplaceDual (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {δ : V} (hδ : δ ∈ interior (convexHull ℝ (S : Set V))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (logLaplaceDual S c) δ := by
  set x : V := logLaplaceDual S c δ
  have hgx : gradient (logLaplace S c) x = δ :=
    gradient_logLaplace_logLaplaceDual hc_pos hc_sum hspan hδ
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (gradient (logLaplace S c)) x :=
    ((contDiff_logLaplace hc_pos hc_sum).gradient_right (m := (⊤ : ℕ∞)) (by simp)).contDiffAt
  have hcoerc := exists_coercive_hessianOperator_logLaplace hc_pos hc_sum hspan x
  let e : V ≃L[ℝ] V := continuousLinearEquivOfCoercive hcoerc.choose_spec.1 hcoerc.choose_spec.2
  have hfd : HasFDerivAt (gradient (logLaplace S c)) (e : V →L[ℝ] V) x := by
    rw [coe_continuousLinearEquivOfCoercive]
    exact (contDiffAt_two_logLaplace hc_pos hc_sum x).hasStrictFDerivAt_gradient.hasFDerivAt
  have hloc_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (hcd.localInverse hfd (by simp)) (gradient (logLaplace S c) x) :=
    hcd.to_localInverse hfd (by simp)
  have hstr' : HasStrictFDerivAt (gradient (logLaplace S c)) (e : V →L[ℝ] V) x :=
    hcd.hasStrictFDerivAt hfd (by simp)
  have hev : logLaplaceDual S c =ᶠ[𝓝 (gradient (logLaplace S c) x)]
      hcd.localInverse hfd (by simp) :=
    hstr'.localInverse_unique
      (Eventually.of_forall (logLaplaceDual_gradient_logLaplace hc_pos hc_sum hspan))
  rw [← hgx]
  exact hloc_cd.congr_of_eventuallyEq hev

/-- `logLaplaceDual S c` is `C²` at every `δ ∈ interior (convexHull ℝ (S : Set V))`. -/
theorem contDiffAt_logLaplaceDual (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {δ : V} (hδ : δ ∈ interior (convexHull ℝ (S : Set V))) :
    ContDiffAt ℝ 2 (logLaplaceDual S c) δ :=
  (contDiffAt_top_logLaplaceDual hc_pos hc_sum hspan hδ).of_le (by simp)

/-- Pointwise `C^∞` smoothness of `logLaplaceRate S c` on `interior (convexHull ℝ (S : Set V))`. -/
theorem contDiffAt_top_logLaplaceRate (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {δ : V} (hδ : δ ∈ interior (convexHull ℝ (S : Set V))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (logLaplaceRate S c) δ := by
  have hs := contDiffAt_top_logLaplaceDual hc_pos hc_sum hspan hδ
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z ↦ ⟪logLaplaceDual S c z, z⟫_ℝ - logLaplace S c (logLaplaceDual S c z)) δ :=
    (hs.inner ℝ contDiffAt_id).sub ((contDiff_logLaplace hc_pos hc_sum).contDiffAt.comp δ hs)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hδ] with z hz
  exact logLaplaceRate_eq_inner_sub_logLaplace hc_pos hc_sum hspan hz

/-- `logLaplaceRate S c` is `C³` at every `δ ∈ interior (convexHull ℝ (S : Set V))`. -/
theorem contDiffAt_logLaplaceRate (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {δ : V} (hδ : δ ∈ interior (convexHull ℝ (S : Set V))) :
    ContDiffAt ℝ 3 (logLaplaceRate S c) δ :=
  (contDiffAt_top_logLaplaceRate hc_pos hc_sum hspan hδ).of_le (by simp)

/-- Lipschitz continuity of `logLaplaceDual S c` on any compact `K ⊆ interior (convexHull ℝ S)`. -/
theorem exists_lipschitzOnWith_logLaplaceDual_of_isCompact (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ interior (convexHull ℝ (S : Set V))) :
    ∃ L : NNReal, LipschitzOnWith L (logLaplaceDual S c) K := by
  have hcd : ContDiffOn ℝ 1 (logLaplaceDual S c) (interior (convexHull ℝ (S : Set V))) :=
    fun _ hz ↦ ((contDiffAt_top_logLaplaceDual hc_pos hc_sum hspan hz).of_le
      (by simp)).contDiffWithinAt
  exact ((hcd.locallyLipschitzOn (convex_convexHull ℝ (S : Set V)).interior).mono
    hKU).exists_lipschitzOnWith_of_compact hK

/-- Lipschitz continuity of `δ ↦ hessianOperator (logLaplace S c) (logLaplaceDual S c δ)` on any
compact `K ⊆ interior (convexHull ℝ S)`. -/
theorem exists_lipschitzOnWith_hessian_comp_logLaplaceDual_of_isCompact (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ interior (convexHull ℝ (S : Set V))) :
    ∃ L : NNReal,
      LipschitzOnWith L (fun δ ↦ hessianOperator (logLaplace S c) (logLaplaceDual S c δ)) K := by
  have hcd_H : ContDiff ℝ (⊤ : ℕ∞) (hessianOperator (logLaplace S c)) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (contDiff_logLaplace hc_pos hc_sum).contDiffAt.contDiffAt_hessianOperator (m := (⊤ : ℕ∞))
        (by simp)
  have hcd : ContDiffOn ℝ 1 (fun δ ↦ hessianOperator (logLaplace S c) (logLaplaceDual S c δ))
      (interior (convexHull ℝ (S : Set V))) := fun z hz ↦
    ((hcd_H.contDiffAt.comp z (contDiffAt_top_logLaplaceDual hc_pos hc_sum hspan hz)).of_le
      (by simp)).contDiffWithinAt
  exact ((hcd.locallyLipschitzOn (convex_convexHull ℝ (S : Set V)).interior).mono
    hKU).exists_lipschitzOnWith_of_compact hK

/-- Gradient of `logLaplaceRate S c` at `δ ∈ interior (convexHull ℝ (S : Set V))`. -/
theorem hasGradientAt_logLaplaceRate (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {δ : V} (hδ : δ ∈ interior (convexHull ℝ (S : Set V))) :
    HasGradientAt (logLaplaceRate S c) (logLaplaceDual S c δ) δ := by
  have hx := (strictConvexOn_logLaplace hc_pos hc_sum hspan).hasGradientAt_fenchelConjugate_toReal
    (differentiable_logLaplace hc_pos hc_sum) (logLaplaceDual S c δ)
  rwa [gradient_logLaplace_logLaplaceDual hc_pos hc_sum hspan hδ, ← logLaplaceRate_def] at hx

/-- Identification of `hessianOperator (logLaplaceRate S c) (gradient (logLaplace S c) s₀)` with
the inverse of `continuousLinearEquivOfCoercive hc₀ hcoerc₀`. -/
theorem hessianOperator_logLaplaceRate_eq_symm (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {s₀ : V} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hcoerc₀ : ∀ u : V, m₀ * ‖u‖ ^ 2 ≤ ⟪hessianOperator (logLaplace S c) s₀ u, u⟫_ℝ) :
    hessianOperator (logLaplaceRate S c) (gradient (logLaplace S c) s₀) =
      ((continuousLinearEquivOfCoercive hm₀ hcoerc₀).symm : V →L[ℝ] V) := by
  let e : V ≃L[ℝ] V := continuousLinearEquivOfCoercive hm₀ hcoerc₀
  have hstr : HasStrictFDerivAt (gradient (logLaplace S c)) (e : V →L[ℝ] V) s₀ := by
    rw [coe_continuousLinearEquivOfCoercive]
    exact (contDiffAt_two_logLaplace hc_pos hc_sum s₀).hasStrictFDerivAt_gradient
  simpa only [logLaplaceRate_def] using
    (strictConvexOn_logLaplace hc_pos hc_sum hspan).hessianOperator_fenchelConjugate_eq
      (differentiable_logLaplace hc_pos hc_sum) hstr

/-- Local third-order Taylor expansion of `logLaplaceRate S c` around any
`δ₀ ∈ interior (convexHull ℝ (S : Set V))`. -/
theorem exists_taylor_logLaplaceRate (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    {δ₀ : V} (hδ₀ : δ₀ ∈ interior (convexHull ℝ (S : Set V))) :
    ∃ r > 0, ∃ C > 0, ∀ δ ∈ Metric.ball δ₀ r,
      |logLaplaceRate S c δ - logLaplaceRate S c δ₀ - ⟪logLaplaceDual S c δ₀, δ - δ₀⟫_ℝ -
          (1 / 2 : ℝ) * ⟪hessianOperator (logLaplaceRate S c) δ₀ (δ - δ₀), δ - δ₀⟫_ℝ| ≤
        C * ‖δ - δ₀‖ ^ 3 := by
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, closedBall δ₀ r ⊆ interior (convexHull ℝ (S : Set V)) :=
    nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hδ₀)
  have hcont3 : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ 3 (logLaplaceRate S c) z‖)
      (closedBall δ₀ r) := fun z hz ↦
    (((contDiffAt_top_logLaplaceRate hc_pos hc_sum hspan (hball hz)).iteratedFDeriv_right
      (i := 3) (m := 0) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall δ₀ r).exists_bound_of_continuousOn hcont3
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  let C : ℝ := M' / 6 + 1
  refine ⟨r, hr, C, by positivity, fun δ hδ ↦ ?_⟩
  let y : V := δ - δ₀
  have hδ_lt : ‖y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm, y] using hδ
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, δ₀ + t • y ∈ closedBall δ₀ r := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hδ_lt.le (norm_nonneg y) zero_le_one).trans_eq (one_mul r)
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := logLaplaceRate S c)
    (x := δ₀) (y := y) fun t ht ↦
      (contDiffAt_top_logLaplaceRate hc_pos hc_sum hspan (hball (hseg t ht))).of_le (by simp)
  rw [show δ₀ + y = δ from add_sub_cancel δ₀ δ] at htaylor
  have hsum_eq : ∑ k ∈ Finset.range (2 + 1),
      (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k (logLaplaceRate S c) δ₀ (fun _ ↦ y) =
      logLaplaceRate S c δ₀ + ⟪logLaplaceDual S c δ₀, y⟫_ℝ +
        (1 / 2 : ℝ) * ⟪hessianOperator (logLaplaceRate S c) δ₀ y, y⟫_ℝ := by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      inv_one, smul_eq_mul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
      iteratedFDeriv_two_apply]
    rw [(hasGradientAt_logLaplaceRate hc_pos hc_sum hspan hδ₀).hasFDerivAt.fderiv,
      toDual_apply_apply, inner_hessianOperator_left]
    ring
  have hrem_eq : logLaplaceRate S c δ - logLaplaceRate S c δ₀ - ⟪logLaplaceDual S c δ₀, y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪hessianOperator (logLaplaceRate S c) δ₀ y, y⟫_ℝ =
      (2⁻¹ : ℝ) * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 * iteratedFDeriv ℝ 3 (logLaplaceRate S c) (δ₀ + t • y) (fun _ ↦ y) := by
    rw [hsum_eq] at htaylor
    simp only [Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul] at htaylor
    linarith
  have hint_bound : |∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 * iteratedFDeriv ℝ 3 (logLaplaceRate S c) (δ₀ + t • y) (fun _ ↦ y)| ≤
      (M' / 3) * ‖y‖ ^ 3 := by
    have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖(1 - t) ^ 2 * iteratedFDeriv ℝ 3 (logLaplaceRate S c) (δ₀ + t • y) (fun _ ↦ y)‖ ≤
          (1 - t) ^ 2 * (M' * ‖y‖ ^ 3) := fun t ht ↦ by
      have h1t : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
      refine mul_le_mul_of_nonneg_left ?_ h1t
      have hop := (iteratedFDeriv ℝ 3 (logLaplaceRate S c) (δ₀ + t • y)).le_opNorm (fun _ ↦ y)
      simp only [Finset.prod_const, Finset.card_fin, Real.norm_eq_abs] at hop
      have hMt : ‖iteratedFDeriv ℝ 3 (logLaplaceRate S c) (δ₀ + t • y)‖ ≤ M' := by
        have h := hM (δ₀ + t • y) (hseg t ⟨ht.1.le, ht.2⟩)
        rw [Real.norm_eq_abs, abs_norm] at h
        exact h.trans (le_max_left M 0)
      exact hop.trans (mul_le_mul_of_nonneg_right hMt (pow_nonneg (norm_nonneg y) 3))
    have hint_poly : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 / 3) ((1 - t) ^ 2) t := fun t _ ↦
        ((((hasDerivAt_id t).const_sub 1).pow 3).neg.div_const 3).congr_deriv
          (by simp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2).intervalIntegrable 0 1)]
      norm_num
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1,
            (1 - t) ^ 2 * iteratedFDeriv ℝ 3 (logLaplaceRate S c) (δ₀ + t • y) (fun _ ↦ y)‖
        ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (M' * ‖y‖ ^ 3) :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hle)
            ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2 * (M' * ‖y‖ ^ 3)).intervalIntegrable
              0 1)
      _ = (M' / 3) * ‖y‖ ^ 3 := by rw [intervalIntegral.integral_mul_const, hint_poly]; ring
  change |logLaplaceRate S c δ - logLaplaceRate S c δ₀ - ⟪logLaplaceDual S c δ₀, y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪hessianOperator (logLaplaceRate S c) δ₀ y, y⟫_ℝ| ≤ C * ‖y‖ ^ 3
  rw [hrem_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
  have hy3 : 0 ≤ ‖y‖ ^ 3 := pow_nonneg (norm_nonneg y) 3
  have hstep : (2⁻¹ : ℝ) * ((M' / 3) * ‖y‖ ^ 3) ≤ C * ‖y‖ ^ 3 := by
    dsimp only [C]; nlinarith
  linarith [mul_le_mul_of_nonneg_left hint_bound (by positivity : (0 : ℝ) ≤ 2⁻¹)]

/-- Cubic Taylor remainder for the tilted concave objective
`ψ(δ) = ⟪δ, s₀⟫_ℝ - logLaplaceRate S c δ` around `δ₀ = gradient (logLaplace S c) s₀`. -/
theorem exists_taylor_tiltedObjective (hc_pos : ∀ v ∈ S, 0 < c v) (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    (s₀ : V) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hcoerc₀ : ∀ u : V, m₀ * ‖u‖ ^ 2 ≤ ⟪hessianOperator (logLaplace S c) s₀ u, u⟫_ℝ) :
    let δ₀ := gradient (logLaplace S c) s₀
    let ψ : V → ℝ := fun δ ↦ ⟪δ, s₀⟫_ℝ - logLaplaceRate S c δ
    ψ δ₀ = logLaplace S c s₀ ∧
    ∃ r₀ > 0, ∃ C > 0, ∀ δ ∈ Metric.ball δ₀ r₀,
      |ψ δ - ψ δ₀ + (1 / 2 : ℝ) *
          ⟪(continuousLinearEquivOfCoercive hm₀ hcoerc₀).symm (δ - δ₀), δ - δ₀⟫_ℝ| ≤
        C * ‖δ - δ₀‖ ^ 3 := by
  intro δ₀ ψ
  have hδ₀ : δ₀ ∈ interior (convexHull ℝ (S : Set V)) := by
    rw [← range_gradient_logLaplace_eq_interior_convexHull hc_pos hc_sum hspan]
    exact ⟨s₀, rfl⟩
  have hs₀ : logLaplaceDual S c δ₀ = s₀ :=
    logLaplaceDual_gradient_logLaplace hc_pos hc_sum hspan s₀
  have hψ0 : ψ δ₀ = logLaplace S c s₀ := by
    dsimp only [ψ]
    rw [logLaplaceRate_eq_inner_sub_logLaplace hc_pos hc_sum hspan hδ₀, hs₀, real_inner_comm]
    ring
  refine ⟨hψ0, ?_⟩
  obtain ⟨r₀, hr₀, C, hC, hrem⟩ := exists_taylor_logLaplaceRate hc_pos hc_sum hspan hδ₀
  refine ⟨r₀, hr₀, C, hC, fun δ hδ ↦ ?_⟩
  have hhess : hessianOperator (logLaplaceRate S c) δ₀ =
      ((continuousLinearEquivOfCoercive hm₀ hcoerc₀).symm : V →L[ℝ] V) :=
    hessianOperator_logLaplaceRate_eq_symm hc_pos hc_sum hspan hm₀ hcoerc₀
  have hspec := hrem δ hδ
  rw [hs₀, hhess] at hspec
  have hlin : ⟪s₀, δ - δ₀⟫_ℝ = ⟪δ, s₀⟫_ℝ - ⟪δ₀, s₀⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm s₀ δ, real_inner_comm s₀ δ₀]
  have heq : ψ δ - ψ δ₀ + (1 / 2 : ℝ) *
        ⟪(continuousLinearEquivOfCoercive hm₀ hcoerc₀).symm (δ - δ₀), δ - δ₀⟫_ℝ =
      -(logLaplaceRate S c δ - logLaplaceRate S c δ₀ - ⟪s₀, δ - δ₀⟫_ℝ -
        (1 / 2 : ℝ) *
          ⟪(continuousLinearEquivOfCoercive hm₀ hcoerc₀).symm (δ - δ₀), δ - δ₀⟫_ℝ) := by
    dsimp only [ψ]
    rw [hlin]
    ring
  rw [heq, abs_neg]
  simpa using hspec

/-- Global quadratic concavity bound for the tilted objective
`ψ(δ) = ⟪δ, s₀⟫_ℝ - logLaplaceRate S c δ` on `convexHull ℝ (S : Set V)`. -/
theorem exists_tiltedObjective_quadratic_upper_bound (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1) :
    ∃ c_quad > 0, ∀ s₀ : V, ∀ δ ∈ convexHull ℝ (S : Set V),
      (⟪δ, s₀⟫_ℝ - logLaplaceRate S c δ) -
        (⟪gradient (logLaplace S c) s₀, s₀⟫_ℝ -
          logLaplaceRate S c (gradient (logLaplace S c) s₀)) ≤
        -c_quad * ‖δ - gradient (logLaplace S c) s₀‖ ^ 2 := by
  obtain ⟨L, hLpos, hLip⟩ := exists_hasLipschitzGrad_logLaplace hc_pos hc_sum
  refine ⟨1 / (2 * L), by positivity, fun s₀ δ hδ ↦ ?_⟩
  have hle := toReal_fenchelConjugate_grad_add_inner_add_sq_le hLpos
    (convexOn_logLaplace hc_pos hc_sum) hLip s₀
    (fenchelConjugate_logLaplace_ne_top hc_pos hδ)
  simp only [← logLaplaceRate_apply] at hle
  have hlin : ⟪s₀, δ - gradient (logLaplace S c) s₀⟫_ℝ =
      ⟪δ, s₀⟫_ℝ - ⟪gradient (logLaplace S c) s₀, s₀⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm s₀ δ,
      real_inner_comm s₀ (gradient (logLaplace S c) s₀)]
  rw [hlin] at hle
  linarith

/-- Centered two-sided quadratic bounds for `logLaplaceRate S c` when
`gradient (logLaplace S c) 0 = 0`. -/
theorem exists_logLaplaceRate_quadratic_bounds (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    (h0 : gradient (logLaplace S c) 0 = 0) :
    0 ∈ interior (convexHull ℝ (S : Set V)) ∧
      logLaplaceDual S c 0 = 0 ∧
      logLaplaceRate S c 0 = 0 ∧
      (∃ c₁ > 0, ∀ δ ∈ convexHull ℝ (S : Set V), c₁ * ‖δ‖ ^ 2 ≤ logLaplaceRate S c δ) ∧
      (∀ {K : Set V}, IsCompact K → K ⊆ interior (convexHull ℝ (S : Set V)) →
        ∃ c₂ > 0, ∀ δ ∈ K, logLaplaceRate S c δ ≤ c₂ * ‖δ‖ ^ 2) := by
  have h0_mem : 0 ∈ interior (convexHull ℝ (S : Set V)) := by
    rw [← range_gradient_logLaplace_eq_interior_convexHull hc_pos hc_sum hspan]
    exact ⟨0, h0⟩
  have hs0 : logLaplaceDual S c 0 = 0 := by
    have h := logLaplaceDual_gradient_logLaplace hc_pos hc_sum hspan 0
    rwa [h0] at h
  have hφ0 : logLaplaceRate S c 0 = 0 := by
    rw [logLaplaceRate_eq_inner_sub_logLaplace hc_pos hc_sum hspan h0_mem, hs0, inner_zero_left,
      logLaplace_zero hc_sum, sub_zero]
  refine ⟨h0_mem, hs0, hφ0, ?_, ?_⟩
  · obtain ⟨c₁, hc₁, hup⟩ := exists_tiltedObjective_quadratic_upper_bound hc_pos hc_sum
    refine ⟨c₁, hc₁, fun δ hδ ↦ ?_⟩
    have h := hup 0 δ hδ
    rw [h0, hφ0, inner_zero_right, inner_zero_right, sub_zero, sub_zero, sub_zero] at h
    linarith
  · intro K hK hKU
    obtain ⟨K₁, hK₁_comp, _, hK₁_conv, hK₀_K₁, hK₁_U⟩ :=
      Convex.exists_isCompact_isClosed_convex_between (hK.insert 0) isOpen_interior
        (convex_convexHull ℝ (S : Set V)).interior (insert_subset_iff.mpr ⟨h0_mem, hKU⟩)
    have hcd2 : ContDiffOn ℝ 2 (logLaplaceRate S c) (interior (convexHull ℝ (S : Set V))) :=
      fun z hz ↦ ((contDiffAt_logLaplaceRate hc_pos hc_sum hspan hz).of_le
        (by norm_num)).contDiffWithinAt
    have hcont_d2 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ (logLaplaceRate S c)) z‖) K₁ :=
      fun z hz ↦
        ((((contDiffAt_top_logLaplaceRate hc_pos hc_sum hspan (hK₁_U hz)).fderiv_right
          (m := 1) (by norm_num)).fderiv_right
          (m := 0) (by norm_num)).continuousAt.norm).continuousWithinAt
    obtain ⟨M, hM⟩ := hK₁_comp.exists_bound_of_continuousOn hcont_d2
    let M' : ℝ := max M 0
    refine ⟨M' / 2 + 1, by positivity, fun δ hδ ↦ ?_⟩
    have htaylor := Convex.norm_taylorRemainder_le_of_convex isOpen_interior hcd2 hK₁_conv hK₁_U
      (fun z hz ↦ by
        have h := hM z hz; rw [Real.norm_eq_abs, abs_norm] at h; exact h.trans (le_max_left M 0))
      (hK₀_K₁ (mem_insert_of_mem 0 hδ)) (hK₀_K₁ (mem_insert 0 K))
    have hfd0 : fderiv ℝ (logLaplaceRate S c) 0 = 0 := by
      rw [(hasGradientAt_logLaplaceRate hc_pos hc_sum hspan h0_mem).hasFDerivAt.fderiv, hs0,
        map_zero]
    rw [Convex.taylorRemainder_def, hφ0, hfd0, zero_apply, sub_zero, sub_zero, sub_zero,
      Real.norm_eq_abs] at htaylor
    have hle1 : logLaplaceRate S c δ ≤ (M' / 2) * ‖δ‖ ^ 2 := (le_abs_self _).trans htaylor
    nlinarith [sq_nonneg ‖δ‖]

end RateAndDual

/-! ### 5. Orthogonal symmetry invariance and ray monotonicity -/

section SymmetryAndMonotonicity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Finset V} {c : V → ℝ}

private lemma image_isometry_eq_self [DecidableEq V] (g : V ≃ₗᵢ[ℝ] V) (hSg : ∀ v ∈ S, g v ∈ S) :
    S.image g = S :=
  Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hSg)
    (by rw [Finset.card_image_of_injective S g.injective])

/-- Invariance of `expPoly S c` under any `g : V ≃ₗᵢ[ℝ] V` preserving `(S, c)`. -/
theorem expPoly_map_isometry (g : V ≃ₗᵢ[ℝ] V) (hSg : ∀ v ∈ S, g v ∈ S)
    (hcg : ∀ v ∈ S, c (g v) = c v) (x : V) :
    expPoly S c (g x) = expPoly S c x := by
  classical
  calc expPoly S c (g x)
      = ∑ v ∈ S.image g, c v * Real.exp ⟪g x, v⟫_ℝ := by
          rw [image_isometry_eq_self g hSg, expPoly_apply]
    _ = ∑ v ∈ S, c (g v) * Real.exp ⟪g x, g v⟫_ℝ := Finset.sum_image fun _ _ _ _ h ↦ g.injective h
    _ = ∑ v ∈ S, c v * Real.exp ⟪x, v⟫_ℝ :=
          Finset.sum_congr rfl fun v hv ↦ by rw [hcg v hv, g.inner_map_map]
    _ = expPoly S c x := (expPoly_apply S c x).symm

/-- Invariance of `logLaplace S c` under any `g : V ≃ₗᵢ[ℝ] V` preserving `(S, c)`. -/
theorem logLaplace_map_isometry (g : V ≃ₗᵢ[ℝ] V) (hSg : ∀ v ∈ S, g v ∈ S)
    (hcg : ∀ v ∈ S, c (g v) = c v) (x : V) :
    logLaplace S c (g x) = logLaplace S c x := by
  rw [logLaplace_apply, expPoly_map_isometry g hSg hcg x, ← logLaplace_apply]

/-- Equivariance of `gradient (logLaplace S c)` under any `g : V ≃ₗᵢ[ℝ] V` preserving `(S, c)`. -/
theorem gradient_logLaplace_map_isometry [CompleteSpace V] (g : V ≃ₗᵢ[ℝ] V)
    (hSg : ∀ v ∈ S, g v ∈ S) (hcg : ∀ v ∈ S, c (g v) = c v) (x : V) :
    gradient (logLaplace S c) (g x) = g (gradient (logLaplace S c) x) := by
  have hcomp : logLaplace S c ∘ g = logLaplace S c := funext (logLaplace_map_isometry g hSg hcg)
  have hgrad := gradient_comp_linearIsometryEquiv_right g (logLaplace S c) x
  rw [hcomp] at hgrad
  exact (g.eq_symm_apply.mp hgrad).symm

/-- Invariance of `logLaplaceRate S c` under any `g : V ≃ₗᵢ[ℝ] V` preserving `(S, c)`. -/
theorem logLaplaceRate_map_isometry (g : V ≃ₗᵢ[ℝ] V) (hSg : ∀ v ∈ S, g v ∈ S)
    (hcg : ∀ v ∈ S, c (g v) = c v) (δ : V) :
    logLaplaceRate S c (g δ) = logLaplaceRate S c δ := by
  have hconj : fenchelConjugate (innerₗ V) (fun u ↦ (logLaplace S c u : EReal)) (g δ) =
      fenchelConjugate (innerₗ V) (fun u ↦ (logLaplace S c u : EReal)) δ := by
    apply le_antisymm
    · refine fenchelConjugate_le (innerₗ V) fun u ↦ ?_
      have hle := sub_le_fenchelConjugate (innerₗ V)
        (f := fun z ↦ (logLaplace S c z : EReal)) (g.symm u) δ
      have hinner : ⟪g.symm u, δ⟫_ℝ = ⟪u, g δ⟫_ℝ := by
        rw [← g.inner_map_map (g.symm u) δ, g.apply_symm_apply]
      have hlog : logLaplace S c (g.symm u) = logLaplace S c u := by
        have h := logLaplace_map_isometry g hSg hcg (g.symm u)
        rw [g.apply_symm_apply] at h; exact h.symm
      simpa only [innerₗ_apply_apply, hinner, hlog] using hle
    · refine fenchelConjugate_le (innerₗ V) fun u ↦ ?_
      have hle := sub_le_fenchelConjugate (innerₗ V)
        (f := fun z ↦ (logLaplace S c z : EReal)) (g u) (g δ)
      have hinner : ⟪g u, g δ⟫_ℝ = ⟪u, δ⟫_ℝ := g.inner_map_map u δ
      have hlog : logLaplace S c (g u) = logLaplace S c u := logLaplace_map_isometry g hSg hcg u
      simpa only [innerₗ_apply_apply, hinner, hlog] using hle
  rw [logLaplaceRate_apply, logLaplaceRate_apply, hconj]

/-- Equivariance of `logLaplaceDual S c` under any `g : V ≃ₗᵢ[ℝ] V` preserving `(S, c)`. -/
theorem logLaplaceDual_map_isometry [CompleteSpace V] (g : V ≃ₗᵢ[ℝ] V) (hSg : ∀ v ∈ S, g v ∈ S)
    (hcg : ∀ v ∈ S, c (g v) = c v) (δ : V) :
    logLaplaceDual S c (g δ) = g (logLaplaceDual S c δ) := by
  have hcomp : logLaplaceRate S c ∘ g = logLaplaceRate S c :=
    funext (logLaplaceRate_map_isometry g hSg hcg)
  have hgrad := gradient_comp_linearIsometryEquiv_right g (logLaplaceRate S c) δ
  rw [hcomp] at hgrad
  rw [logLaplaceDual_apply, logLaplaceDual_apply]
  exact (g.eq_symm_apply.mp hgrad).symm

private lemma reflection_orth_fix (α x : V) (hx : ⟪x, α⟫_ℝ = 0) :
    Submodule.reflection (ℝ ∙ α)ᗮ x = x := by
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_left]

private lemma reflection_orth_neg (α : V) :
    Submodule.reflection (ℝ ∙ α)ᗮ α = -α := by
  rw [Submodule.reflection_orthogonal_apply,
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self α)]

/-- Hyperplane reflection invariance: if `Submodule.reflection (ℝ ∙ α)ᗮ` preserves `(S, c)` and `S`
is full-dimensional, then `⟪gradient (logLaplace S c) x, α⟫_ℝ = 0 ↔ ⟪x, α⟫_ℝ = 0`. -/
theorem inner_gradient_logLaplace_eq_zero_iff [FiniteDimensional ℝ V] (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤) {α : V}
    (hSα : ∀ v ∈ S, Submodule.reflection (ℝ ∙ α)ᗮ v ∈ S)
    (hcα : ∀ v ∈ S, c (Submodule.reflection (ℝ ∙ α)ᗮ v) = c v) (x : V) :
    ⟪gradient (logLaplace S c) x, α⟫_ℝ = 0 ↔ ⟪x, α⟫_ℝ = 0 := by
  set g := Submodule.reflection (ℝ ∙ α)ᗮ
  constructor
  · intro hgrad0
    have hg_grad : g (gradient (logLaplace S c) x) = gradient (logLaplace S c) x :=
      reflection_orth_fix α _ hgrad0
    rw [← gradient_logLaplace_map_isometry g hSα hcα x] at hg_grad
    have hgx : g x = x := (strictConvexOn_logLaplace hc_pos hc_sum hspan).injective_gradient
      (differentiable_logLaplace hc_pos hc_sum) hg_grad
    have hinner : ⟪x, α⟫_ℝ = -⟪x, α⟫_ℝ := by
      calc ⟪x, α⟫_ℝ = ⟪g x, g α⟫_ℝ := (g.inner_map_map x α).symm
        _ = -⟪x, α⟫_ℝ := by rw [hgx, reflection_orth_neg α, inner_neg_right]
    linarith
  · intro hx0
    have hgx : g x = x := reflection_orth_fix α x hx0
    have hg_grad : g (gradient (logLaplace S c) x) = gradient (logLaplace S c) x := by
      rw [← gradient_logLaplace_map_isometry g hSα hcα x, hgx]
    have hinner : ⟪gradient (logLaplace S c) x, α⟫_ℝ = -⟪gradient (logLaplace S c) x, α⟫_ℝ := by
      calc ⟪gradient (logLaplace S c) x, α⟫_ℝ
          = ⟪g (gradient (logLaplace S c) x), g α⟫_ℝ := (g.inner_map_map _ _).symm
        _ = -⟪gradient (logLaplace S c) x, α⟫_ℝ := by
            rw [hg_grad, reflection_orth_neg α, inner_neg_right]
    linarith

/-- Dual hyperplane reflection invariance on `interior (convexHull ℝ (S : Set V))`:
`⟪δ, α⟫_ℝ = 0 ↔ ⟪logLaplaceDual S c δ, α⟫_ℝ = 0`. -/
theorem inner_logLaplaceDual_eq_zero_iff [FiniteDimensional ℝ V] (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤) {α : V}
    (hSα : ∀ v ∈ S, Submodule.reflection (ℝ ∙ α)ᗮ v ∈ S)
    (hcα : ∀ v ∈ S, c (Submodule.reflection (ℝ ∙ α)ᗮ v) = c v)
    {δ : V} (hδ : δ ∈ interior (convexHull ℝ (S : Set V))) :
    ⟪δ, α⟫_ℝ = 0 ↔ ⟪logLaplaceDual S c δ, α⟫_ℝ = 0 := by
  have h := inner_gradient_logLaplace_eq_zero_iff hc_pos hc_sum hspan hSα hcα
    (logLaplaceDual S c δ)
  rwa [gradient_logLaplace_logLaplaceDual hc_pos hc_sum hspan hδ] at h

/-- Strict monotonicity of `t ↦ logLaplace S c (t • η)` on `[0, ∞)` when
`gradient (logLaplace S c) 0 = 0` and `η ≠ 0`. -/
theorem strictMonoOn_logLaplace_smul [FiniteDimensional ℝ V] (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    (h0 : gradient (logLaplace S c) 0 = 0) {η : V} (hη : η ≠ 0) :
    StrictMonoOn (fun t : ℝ ↦ logLaplace S c (t • η)) (Ici 0) := by
  let φ : ℝ → ℝ := fun t ↦ logLaplace S c (t • η)
  let ψ : ℝ → ℝ := fun t ↦ ⟪gradient (logLaplace S c) (t • η), η⟫_ℝ
  have hderiv1 : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ s • η) η t := by
      simpa using (hasDerivAt_id t).smul_const η
    simpa [φ, ψ, Function.comp_def, toDual_apply_apply] using
      (differentiable_logLaplace hc_pos hc_sum (t • η)).hasGradientAt.hasFDerivAt.comp_hasDerivAt
        t hpath
  have hderiv2 : ∀ t : ℝ,
      HasDerivAt ψ ⟪hessianOperator (logLaplace S c) (t • η) η, η⟫_ℝ t := fun t ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ s • η) η t := by
      simpa using (hasDerivAt_id t).smul_const η
    have hg :=
      (contDiffAt_two_logLaplace hc_pos hc_sum (t • η)).hasStrictFDerivAt_gradient.hasFDerivAt
    have hcomp := (innerSL ℝ η).hasFDerivAt.comp_hasDerivAt t (hg.comp_hasDerivAt t hpath)
    have hfn : (fun s : ℝ ↦ ⟪η, gradient (logLaplace S c) (s • η)⟫_ℝ) = ψ :=
      funext fun s ↦ real_inner_comm _ _
    have hval : ⟪η, hessianOperator (logLaplace S c) (t • η) η⟫_ℝ =
        ⟪hessianOperator (logLaplace S c) (t • η) η, η⟫_ℝ := real_inner_comm _ _
    rw [← hfn, ← hval]
    simpa only [Function.comp_def, innerSL_apply_apply] using hcomp
  have hψ_mono : StrictMono ψ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hderiv2 t).deriv]
    exact hessianOperator_logLaplace_pos hc_pos hc_sum hspan (t • η) hη
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    rw [zero_smul, h0, inner_zero_left]
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hderiv1 t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hderiv1 t).deriv, ← hψ0]
  exact hψ_mono ht

/-- Strict monotonicity of `t ↦ expPoly S c (t • η)` on `[0, ∞)` when
`gradient (logLaplace S c) 0 = 0` and `η ≠ 0`. -/
theorem strictMonoOn_expPoly_smul [FiniteDimensional ℝ V] (hc_pos : ∀ v ∈ S, 0 < c v)
    (hc_sum : ∑ v ∈ S, c v = 1)
    (hspan : Submodule.span ℝ {u : V | ∃ v ∈ S, ∃ v' ∈ S, u = v - v'} = ⊤)
    (h0 : gradient (logLaplace S c) 0 = 0) {η : V} (hη : η ≠ 0) :
    StrictMonoOn (fun t : ℝ ↦ expPoly S c (t • η)) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hexp := Real.exp_strictMono
    (strictMonoOn_logLaplace_smul hc_pos hc_sum hspan h0 hη ht₁ ht₂ hlt)
  dsimp only at hexp
  rwa [exp_logLaplace hc_pos hc_sum, exp_logLaplace hc_pos hc_sum] at hexp

end SymmetryAndMonotonicity

/-! ### 6. `[Nontrivial]` witnesses -/

section Witnesses

/-- Standard basis vector `e₀` of `EuclideanSpace ℝ (Fin 1)`. -/
def e0Euclid1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- Symmetric 2-point walk support `{-e₀, e₀}` on `EuclideanSpace ℝ (Fin 1)`. -/
def symWalk2DSupport : Finset (EuclideanSpace ℝ (Fin 1)) := {-e0Euclid1, e0Euclid1}

/-- Uniform weight `1 / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
def symWalk2DWeight (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 1 / 2

private lemma e0Euclid1_ne_zero : e0Euclid1 ≠ 0 := by
  intro h
  have h0 : e0Euclid1 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp [e0Euclid1] at h0

private lemma neg_e0Euclid1_ne_e0Euclid1 : -e0Euclid1 ≠ e0Euclid1 := by
  intro h
  have h0 : (-e0Euclid1) 0 = e0Euclid1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp [e0Euclid1] at h0
  linarith

/-- On `EuclideanSpace ℝ (Fin 1)`, the symmetric 2-point walk exponential polynomial along `t • e₀`
evaluates to `Real.cosh t`. -/
theorem expPoly_symWalk2D_smul (t : ℝ) :
    expPoly symWalk2DSupport symWalk2DWeight (t • e0Euclid1) = Real.cosh t := by
  rw [expPoly_apply, symWalk2DSupport, Finset.sum_pair neg_e0Euclid1_ne_e0Euclid1]
  have h1 : ⟪t • e0Euclid1, e0Euclid1⟫_ℝ = t := by
    simp [e0Euclid1, EuclideanSpace.inner_single_right]
  have h2 : ⟪t • e0Euclid1, -e0Euclid1⟫_ℝ = -t := by
    rw [inner_neg_right, h1]
  simp only [h2, h1, symWalk2DWeight, Real.cosh_eq]
  ring

/-- Positive `[Nontrivial]` witness: the symmetric 2-point walk `{-e₀, e₀}` with weight `1 / 2` on
`EuclideanSpace ℝ (Fin 1)` satisfies positive probability weights, full difference span, centered
gradient `0`, positive Hessian determinant, and global strict convexity of `logLaplace`. -/
theorem symWalk2D_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      (∀ v ∈ symWalk2DSupport, 0 < symWalk2DWeight v) ∧
      ∑ v ∈ symWalk2DSupport, symWalk2DWeight v = 1 ∧
      Submodule.span ℝ {u : EuclideanSpace ℝ (Fin 1) |
        ∃ v ∈ symWalk2DSupport, ∃ v' ∈ symWalk2DSupport, u = v - v'} = ⊤ ∧
      gradient (logLaplace symWalk2DSupport symWalk2DWeight) 0 = 0 ∧
      0 < (hessianOperator (logLaplace symWalk2DSupport symWalk2DWeight) 0).det ∧
      StrictConvexOn ℝ univ (logLaplace symWalk2DSupport symWalk2DWeight) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨⟨e0Euclid1, 0, e0Euclid1_ne_zero⟩⟩
  have hpos : ∀ v ∈ symWalk2DSupport, 0 < symWalk2DWeight v := fun _ _ ↦ by
    norm_num [symWalk2DWeight]
  have hsum : ∑ v ∈ symWalk2DSupport, symWalk2DWeight v = 1 := by
    rw [symWalk2DSupport, Finset.sum_pair neg_e0Euclid1_ne_e0Euclid1]
    norm_num [symWalk2DWeight]
  have hspan : Submodule.span ℝ {u : EuclideanSpace ℝ (Fin 1) |
      ∃ v ∈ symWalk2DSupport, ∃ v' ∈ symWalk2DSupport, u = v - v'} = ⊤ := by
    rw [span_sub_eq_top_iff_forall_inner_sub]
    intro u hu
    refine ⟨e0Euclid1, by simp [symWalk2DSupport], -e0Euclid1, by simp [symWalk2DSupport], ?_⟩
    rw [sub_neg_eq_add, inner_add_right]
    intro h0
    apply hu
    ext i; fin_cases i
    have hinner : ⟪u, e0Euclid1⟫_ℝ = u 0 := by
      simp [e0Euclid1, EuclideanSpace.inner_single_right]
    change u 0 = 0
    linarith
  have hgrad0 : gradient (logLaplace symWalk2DSupport symWalk2DWeight) 0 = 0 := by
    rw [gradient_logLaplace hpos hsum 0, symWalk2DSupport,
      Finset.sum_pair neg_e0Euclid1_ne_e0Euclid1]
    simp [symWalk2DWeight]
  exact ⟨hnt, hpos, hsum, hspan, hgrad0,
    det_hessianOperator_logLaplace_pos hpos hsum hspan 0,
    strictConvexOn_logLaplace hpos hsum hspan⟩

/-- Negative sharpness witness: on `EuclideanSpace ℝ (Fin 1)`, the singleton support `{0}` with
unit weight `1` satisfies `0 < c v` and `∑ v ∈ {0}, c v = 1`, while failing the spanning condition
and failing strict convexity of `logLaplace`. -/
theorem singletonWalk1D_not_strictConvexOn :
    (∀ v ∈ ({(0 : EuclideanSpace ℝ (Fin 1))} : Finset (EuclideanSpace ℝ (Fin 1))), (0 : ℝ) < 1) ∧
      ∑ _v ∈ ({(0 : EuclideanSpace ℝ (Fin 1))} : Finset (EuclideanSpace ℝ (Fin 1))), (1 : ℝ) = 1 ∧
      Submodule.span ℝ {u : EuclideanSpace ℝ (Fin 1) |
        ∃ v ∈ ({0} : Finset (EuclideanSpace ℝ (Fin 1))),
        ∃ v' ∈ ({0} : Finset (EuclideanSpace ℝ (Fin 1))), u = v - v'} ≠ ⊤ ∧
      ¬ StrictConvexOn ℝ univ
        (logLaplace ({(0 : EuclideanSpace ℝ (Fin 1))} : Finset (EuclideanSpace ℝ (Fin 1)))
          (fun _ ↦ (1 : ℝ))) := by
  let S₀ : Finset (EuclideanSpace ℝ (Fin 1)) := {0}
  let c₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  have hnot_span : Submodule.span ℝ {u : EuclideanSpace ℝ (Fin 1) |
      ∃ v ∈ S₀, ∃ v' ∈ S₀, u = v - v'} ≠ ⊤ := by
    intro htop
    obtain ⟨v, hv, v', hv', hne⟩ :=
      span_sub_eq_top_iff_forall_inner_sub.mp htop e0Euclid1 e0Euclid1_ne_zero
    simp only [S₀, Finset.mem_singleton] at hv hv'
    subst hv; subst hv'; simp at hne
  have hlog_zero : ∀ x, logLaplace S₀ c₀ x = 0 := fun x ↦ by
    simp [S₀, c₀, logLaplace_apply, expPoly_apply]
  have hnot_sc : ¬ StrictConvexOn ℝ univ (logLaplace S₀ c₀) := by
    intro hsc
    have hlt := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 1))) (mem_univ e0Euclid1)
      e0Euclid1_ne_zero.symm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    simp only [hlog_zero, smul_eq_mul, mul_zero, add_zero, lt_self_iff_false] at hlt
  exact ⟨fun _ _ ↦ one_pos, by simp, hnot_span, hnot_sc⟩

end Witnesses

end TauCeti

end

end
