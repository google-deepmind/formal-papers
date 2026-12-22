/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Optimization.FirstOrder.BregmanProximal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Relative Smoothness, Relative Weak Convexity, Local Gradient Variation, and Quartic Kernels

First-order theory of relative smoothness and relative weak convexity with respect to a Bregman
reference potential `φ`, local Lipschitz gradient bounds from two-sided quadratic or `C²` relative
smoothness on compact convex sets, strongly convex composite error bounds and Euclidean
proximal-gradient mapping bounds, and the smooth quartic Bregman kernel
`x ↦ (1 / 4) * ‖x‖ ^ 4 + (1 / 2) * ‖x‖ ^ 2`.

## Main declarations

- `Optimization.IsRelativelySmoothOn`, `Optimization.IsRelativelyWeaklyConvexOn` (`_def`, `_iff`,
  `HasFDerivAt` / `HasGradientAt` forms, Bregman divergence bounds, convexity equivalences
  `L * φ ∓ f`, closure, monotonicity, duality).
- `Optimization.norm_sub_le_of_twoSided_quadratic_convexOn`: Hessian-free local Lipschitz gradient
  theorem on compact convex `K ⊆ W` from two-sided `(L / 2) * ‖·‖ ^ 2 ± f` convexity on open `W`.
- `Optimization.exists_lipschitz_grad_of_twoSided_relativeSmoothOn`,
  `Optimization.exists_compact_convex_and_lipschitz_grad_of_twoSided_relativeSmoothOn`,
  `Optimization.exists_bregmanDivergence_le_on_isCompact`: local `C²` kernel Hessian bounds,
  local Lipschitz gradients of `φ` and `f`, and uniform compact Bregman bounds.
- `Optimization.mul_norm_sub_le_norm_add_sum_subdifferential`,
  `Optimization.mul_norm_sub_le_norm_add_subdifferential`,
  `Optimization.norm_gradMapping_sub_le`, `Optimization.norm_gradMapping_le_norm_add`: strongly
  convex composite error bounds and Euclidean proximal-gradient mapping bounds.
- `Optimization.quarticKernel`, `Optimization.quarticKernelGrad`,
  `Optimization.hasFDerivAt_quarticKernel`, `Optimization.contDiff_quarticKernel`,
  `Optimization.strongConvexOn_quarticKernel`, `Optimization.existsUnique_quarticKernelGrad_eq`,
  `Optimization.existsUnique_quarticKernel_smoothing`: smooth quartic Bregman kernel and radial
  cubic mirror inverse / smoothing step.
- `Optimization.not_isRelativelySmoothOn_pow_four_half_sq`,
  `Optimization.isRelativelySmoothOn_pow_four_quarticKernel`,
  `Optimization.isRelativelyWeaklyConvexOn_neg_pow_four_quarticKernel`,
  `Optimization.not_isRelativelyWeaklyConvexOn_neg_pow_four_half_sq`: nontrivial separation
  witnesses on `ℝ`.

## References

* Chenhan Jin, Shengze Xu, Binghui Xie, Kaiwen Zhou, Fan Jia, et al., *Adaptive Bregman Proximal
  Stochastic Gradient with a Stabilized Barzilai--Borwein Step Size*, arXiv:2608.12009 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal BigOperators

namespace Optimization

/-! ### Relative smoothness and relative weak convexity -/

section RelativeSmoothnessNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` is *`L`-relatively smooth* with respect to a reference potential
`φ : E → ℝ` on a set `s : Set E` if `f x - f y - fderiv ℝ f y (x - y) ≤ L * bregmanDivergence φ x y`
for all `x, y ∈ s`. -/
@[expose]
def IsRelativelySmoothOn (s : Set E) (L : ℝ) (φ f : E → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f x - f y - fderiv ℝ f y (x - y) ≤ L * bregmanDivergence φ x y

/-- Definitional unfolding of `Optimization.IsRelativelySmoothOn`. -/
theorem isRelativelySmoothOn_def (s : Set E) (L : ℝ) (φ f : E → ℝ) :
    IsRelativelySmoothOn s L φ f =
      (∀ x ∈ s, ∀ y ∈ s, f x - f y - fderiv ℝ f y (x - y) ≤ L * bregmanDivergence φ x y) :=
  rfl

@[simp, grind =]
theorem isRelativelySmoothOn_iff {s : Set E} {L : ℝ} {φ f : E → ℝ} :
    IsRelativelySmoothOn s L φ f ↔
      ∀ x ∈ s, ∀ y ∈ s, f x - f y - fderiv ℝ f y (x - y) ≤ L * bregmanDivergence φ x y :=
  Iff.rfl

/-- A function `f : E → ℝ` is *`L`-relatively weakly convex* with respect to a reference potential
`φ : E → ℝ` on a set `s : Set E` if
`-(L * bregmanDivergence φ x y) ≤ f x - f y - fderiv ℝ f y (x - y)` for all `x, y ∈ s`. -/
@[expose]
def IsRelativelyWeaklyConvexOn (s : Set E) (L : ℝ) (φ f : E → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, -(L * bregmanDivergence φ x y) ≤ f x - f y - fderiv ℝ f y (x - y)

/-- Definitional unfolding of `Optimization.IsRelativelyWeaklyConvexOn`. -/
theorem isRelativelyWeaklyConvexOn_def (s : Set E) (L : ℝ) (φ f : E → ℝ) :
    IsRelativelyWeaklyConvexOn s L φ f =
      (∀ x ∈ s, ∀ y ∈ s, -(L * bregmanDivergence φ x y) ≤ f x - f y - fderiv ℝ f y (x - y)) :=
  rfl

@[simp, grind =]
theorem isRelativelyWeaklyConvexOn_iff {s : Set E} {L : ℝ} {φ f : E → ℝ} :
    IsRelativelyWeaklyConvexOn s L φ f ↔
      ∀ x ∈ s, ∀ y ∈ s, -(L * bregmanDivergence φ x y) ≤ f x - f y - fderiv ℝ f y (x - y) :=
  Iff.rfl

/-- `HasFDerivAt` formulation of `IsRelativelySmoothOn`. -/
theorem isRelativelySmoothOn_iff_of_hasFDerivAt {s : Set E} {L : ℝ} {φ f : E → ℝ}
    {φ' f' : E → E →L[ℝ] ℝ} (hφ' : ∀ x ∈ s, HasFDerivAt φ (φ' x) x)
    (hf' : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    IsRelativelySmoothOn s L φ f ↔
      ∀ x ∈ s, ∀ y ∈ s, f x - f y - f' y (x - y) ≤ L * (φ x - φ y - φ' y (x - y)) := by
  rw [isRelativelySmoothOn_iff]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun y hy ↦ by
    rw [(hf' y hy).fderiv, (hφ' y hy).bregmanDivergence_eq]

/-- `HasFDerivAt` formulation of `IsRelativelyWeaklyConvexOn`. -/
theorem isRelativelyWeaklyConvexOn_iff_of_hasFDerivAt {s : Set E} {L : ℝ} {φ f : E → ℝ}
    {φ' f' : E → E →L[ℝ] ℝ} (hφ' : ∀ x ∈ s, HasFDerivAt φ (φ' x) x)
    (hf' : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    IsRelativelyWeaklyConvexOn s L φ f ↔
      ∀ x ∈ s, ∀ y ∈ s, -(L * (φ x - φ y - φ' y (x - y))) ≤ f x - f y - f' y (x - y) := by
  rw [isRelativelyWeaklyConvexOn_iff]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun y hy ↦ by
    rw [(hf' y hy).fderiv, (hφ' y hy).bregmanDivergence_eq]

/-- Symmetry between relative weak convexity of `f` and relative smoothness of `-f`. -/
theorem isRelativelyWeaklyConvexOn_iff_isRelativelySmoothOn_neg {s : Set E} {L : ℝ} {φ f : E → ℝ} :
    IsRelativelyWeaklyConvexOn s L φ f ↔ IsRelativelySmoothOn s L φ (-f) := by
  rw [isRelativelyWeaklyConvexOn_iff, isRelativelySmoothOn_iff]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun y _ ↦ by
    rw [show fderiv ℝ (-f) y = -fderiv ℝ f y from fderiv_neg, neg_apply]
    simp only [Pi.neg_apply]
    constructor <;> intro h <;> linarith

/-- On a convex set `s`, `f` is `L`-relatively smooth with respect to `φ` if and only if
`x ↦ L * φ x - f x` is convex on `s`. -/
theorem isRelativelySmoothOn_iff_convexOn_sub {s : Set E} (hs : Convex ℝ s) {L : ℝ} {φ f : E → ℝ}
    {φ' f' : E → E →L[ℝ] ℝ} (hφ' : ∀ x ∈ s, HasFDerivAt φ (φ' x) x)
    (hf' : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    IsRelativelySmoothOn s L φ f ↔ ConvexOn ℝ s (fun x ↦ L * φ x - f x) := by
  rw [isRelativelySmoothOn_iff_of_hasFDerivAt hφ' hf']
  have hconv := convexOn_iff_tangent_le_of_hasFDerivWithinAt hs
    (f := fun x ↦ L * φ x - f x)
    (fun x hx ↦ ((hφ' x hx).const_mul L |>.sub (hf' x hx)).hasFDerivWithinAt)
  rw [hconv]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by
    simp only [sub_apply, smul_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith

/-- On a convex set `s`, `f` is `L`-relatively weakly convex with respect to `φ` if and only if
`x ↦ L * φ x + f x` is convex on `s`. -/
theorem isRelativelyWeaklyConvexOn_iff_convexOn_add {s : Set E} (hs : Convex ℝ s) {L : ℝ}
    {φ f : E → ℝ} {φ' f' : E → E →L[ℝ] ℝ} (hφ' : ∀ x ∈ s, HasFDerivAt φ (φ' x) x)
    (hf' : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    IsRelativelyWeaklyConvexOn s L φ f ↔ ConvexOn ℝ s (fun x ↦ L * φ x + f x) := by
  rw [isRelativelyWeaklyConvexOn_iff_isRelativelySmoothOn_neg,
    isRelativelySmoothOn_iff_convexOn_sub hs hφ' (fun x hx ↦ (hf' x hx).neg)]
  simp only [Pi.neg_apply, sub_neg_eq_add]

/-- Closure of `IsRelativelySmoothOn` under addition of differentiable functions. -/
theorem IsRelativelySmoothOn.add {s : Set E} {L₁ L₂ : ℝ} {φ f₁ f₂ : E → ℝ}
    (h₁ : IsRelativelySmoothOn s L₁ φ f₁) (h₂ : IsRelativelySmoothOn s L₂ φ f₂)
    (hf₁ : ∀ x ∈ s, DifferentiableAt ℝ f₁ x) (hf₂ : ∀ x ∈ s, DifferentiableAt ℝ f₂ x) :
    IsRelativelySmoothOn s (L₁ + L₂) φ (fun x ↦ f₁ x + f₂ x) := fun x hx y hy ↦ by
  have hd : fderiv ℝ (fun z ↦ f₁ z + f₂ z) y = fderiv ℝ f₁ y + fderiv ℝ f₂ y :=
    ((hf₁ y hy).hasFDerivAt.add (hf₂ y hy).hasFDerivAt).fderiv
  rw [hd, add_apply]
  linarith [h₁ x hx y hy, h₂ x hx y hy]

/-- Closure of `IsRelativelySmoothOn` under nonnegative scalar multiplication. -/
theorem IsRelativelySmoothOn.const_mul {s : Set E} {L c : ℝ} {φ f : E → ℝ}
    (hf : IsRelativelySmoothOn s L φ f) (hc : 0 ≤ c) :
    IsRelativelySmoothOn s (c * L) φ (fun x ↦ c * f x) := fun x hx y hy ↦ by
  have hsmul : fderiv ℝ (fun z ↦ c * f z) y = c • fderiv ℝ f y := by
    rw [show (fun z ↦ c * f z) = c • f from rfl, fderiv_const_smul_field]; rfl
  rw [hsmul, smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hf x hx y hy) hc]

/-- Pointwise Bregman divergence upper bound from `IsRelativelySmoothOn`. -/
theorem IsRelativelySmoothOn.bregmanDivergence_le {s : Set E} {L : ℝ} {φ f : E → ℝ}
    (hf : IsRelativelySmoothOn s L φ f) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    bregmanDivergence f x y ≤ L * bregmanDivergence φ x y :=
  hf x hx y hy

/-- Monotonicity of `IsRelativelySmoothOn` in `L` whenever `bregmanDivergence φ` is nonnegative on
`s`. -/
theorem IsRelativelySmoothOn.mono_of_bregmanDivergence_nonneg {s : Set E} {L₁ L₂ : ℝ} {φ f : E → ℝ}
    (hf : IsRelativelySmoothOn s L₁ φ f) (hL : L₁ ≤ L₂)
    (hφ : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ bregmanDivergence φ x y) :
    IsRelativelySmoothOn s L₂ φ f := fun x hx y hy ↦
  (hf x hx y hy).trans (mul_le_mul_of_nonneg_right hL (hφ x hx y hy))

/-- Every potential `φ` is `1`-relatively smooth with respect to itself on any set `s`. -/
theorem isRelativelySmoothOn_self_one (s : Set E) (φ : E → ℝ) :
    IsRelativelySmoothOn s 1 φ φ := fun x _ y _ ↦ by
  rw [one_mul, bregmanDivergence_def]

/-- The zero function is `0`-relatively smooth with respect to any reference potential `φ`. -/
theorem isRelativelySmoothOn_zero_right (s : Set E) (φ : E → ℝ) :
    IsRelativelySmoothOn s 0 φ (0 : E → ℝ) := fun x _ y _ ↦ by
  simp

/-- Monotonicity of `IsRelativelySmoothOn` in the smoothness parameter `L` when `φ` is convex
and differentiable on `s`. -/
theorem IsRelativelySmoothOn.mono {s : Set E} {L₁ L₂ : ℝ} {φ f : E → ℝ}
    (hf : IsRelativelySmoothOn s L₁ φ f) (hL : L₁ ≤ L₂) (hφ : ConvexOn ℝ s φ)
    (hφd : ∀ x ∈ s, DifferentiableAt ℝ φ x) :
    IsRelativelySmoothOn s L₂ φ f :=
  hf.mono_of_bregmanDivergence_nonneg hL fun x hx y hy ↦ by
    have htan := (strongConvexOn_zero.mpr hφ).add_add_le_of_hasFDerivWithinAt hy hx
      (hφd y hy).hasFDerivAt.hasFDerivWithinAt
    rw [bregmanDivergence_def]; linarith

/-- Closure of `IsRelativelyWeaklyConvexOn` under addition of differentiable functions. -/
theorem IsRelativelyWeaklyConvexOn.add {s : Set E} {L₁ L₂ : ℝ} {φ f₁ f₂ : E → ℝ}
    (h₁ : IsRelativelyWeaklyConvexOn s L₁ φ f₁) (h₂ : IsRelativelyWeaklyConvexOn s L₂ φ f₂)
    (hf₁ : ∀ x ∈ s, DifferentiableAt ℝ f₁ x) (hf₂ : ∀ x ∈ s, DifferentiableAt ℝ f₂ x) :
    IsRelativelyWeaklyConvexOn s (L₁ + L₂) φ (fun x ↦ f₁ x + f₂ x) := by
  rw [isRelativelyWeaklyConvexOn_iff_isRelativelySmoothOn_neg] at h₁ h₂ ⊢
  rw [show -(fun x ↦ f₁ x + f₂ x) = fun x ↦ (-f₁) x + (-f₂) x by ext x; simp; ring]
  exact h₁.add h₂ (fun x hx ↦ (hf₁ x hx).neg) (fun x hx ↦ (hf₂ x hx).neg)

/-- Closure of `IsRelativelyWeaklyConvexOn` under nonnegative scalar multiplication. -/
theorem IsRelativelyWeaklyConvexOn.const_mul {s : Set E} {L c : ℝ} {φ f : E → ℝ}
    (hf : IsRelativelyWeaklyConvexOn s L φ f) (hc : 0 ≤ c) :
    IsRelativelyWeaklyConvexOn s (c * L) φ (fun x ↦ c * f x) := by
  rw [isRelativelyWeaklyConvexOn_iff_isRelativelySmoothOn_neg] at hf ⊢
  rw [show -(fun x ↦ c * f x) = fun x ↦ c * (-f) x by ext x; simp]
  exact hf.const_mul hc

/-- Monotonicity of `IsRelativelyWeaklyConvexOn` in `L` whenever `bregmanDivergence φ` is
nonnegative on `s`. -/
theorem IsRelativelyWeaklyConvexOn.mono_of_bregmanDivergence_nonneg {s : Set E} {L₁ L₂ : ℝ}
    {φ f : E → ℝ} (hf : IsRelativelyWeaklyConvexOn s L₁ φ f) (hL : L₁ ≤ L₂)
    (hφ : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ bregmanDivergence φ x y) :
    IsRelativelyWeaklyConvexOn s L₂ φ f := by
  rw [isRelativelyWeaklyConvexOn_iff_isRelativelySmoothOn_neg] at hf ⊢
  exact hf.mono_of_bregmanDivergence_nonneg hL hφ

/-- Monotonicity of `IsRelativelyWeaklyConvexOn` in the weak-convexity parameter `L` when `φ` is
convex and differentiable on `s`. -/
theorem IsRelativelyWeaklyConvexOn.mono {s : Set E} {L₁ L₂ : ℝ} {φ f : E → ℝ}
    (hf : IsRelativelyWeaklyConvexOn s L₁ φ f) (hL : L₁ ≤ L₂) (hφ : ConvexOn ℝ s φ)
    (hφd : ∀ x ∈ s, DifferentiableAt ℝ φ x) :
    IsRelativelyWeaklyConvexOn s L₂ φ f := by
  rw [isRelativelyWeaklyConvexOn_iff_isRelativelySmoothOn_neg] at hf ⊢
  exact hf.mono hL hφ hφd

end RelativeSmoothnessNormed

section RelativeSmoothnessHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `HasGradientAt` formulation of `IsRelativelySmoothOn` on a real Hilbert space. -/
theorem isRelativelySmoothOn_iff_of_hasGradientAt {s : Set H} {L : ℝ} {φ f : H → ℝ}
    {gφ gf : H → H} (hφ : ∀ x ∈ s, HasGradientAt φ (gφ x) x)
    (hf : ∀ x ∈ s, HasGradientAt f (gf x) x) :
    IsRelativelySmoothOn s L φ f ↔
      ∀ x ∈ s, ∀ y ∈ s, f x - f y - ⟪gf y, x - y⟫_ℝ ≤ L * (φ x - φ y - ⟪gφ y, x - y⟫_ℝ) := by
  simpa only [innerSL_apply_apply] using isRelativelySmoothOn_iff_of_hasFDerivAt
    (fun x hx ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hφ x hx))
    (fun x hx ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x hx))

/-- `HasGradientAt` formulation of `IsRelativelyWeaklyConvexOn` on a real Hilbert space. -/
theorem isRelativelyWeaklyConvexOn_iff_of_hasGradientAt {s : Set H} {L : ℝ} {φ f : H → ℝ}
    {gφ gf : H → H} (hφ : ∀ x ∈ s, HasGradientAt φ (gφ x) x)
    (hf : ∀ x ∈ s, HasGradientAt f (gf x) x) :
    IsRelativelyWeaklyConvexOn s L φ f ↔
      ∀ x ∈ s, ∀ y ∈ s, -(L * (φ x - φ y - ⟪gφ y, x - y⟫_ℝ)) ≤ f x - f y - ⟪gf y, x - y⟫_ℝ := by
  simpa only [innerSL_apply_apply] using isRelativelyWeaklyConvexOn_iff_of_hasFDerivAt
    (fun x hx ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hφ x hx))
    (fun x hx ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x hx))

end RelativeSmoothnessHilbert

/-! ### Local Lipschitz gradients from two-sided relative smoothness -/

section LocalLipschitzGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma abs_taylor_le_of_twoSided_quadratic_convexOn {W : Set H} (hWconv : Convex ℝ W)
    {L : ℝ} {f : H → ℝ} {g : H → H} (hf : ∀ x ∈ W, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hsub : ConvexOn ℝ W (fun x ↦ (L / 2) * ‖x‖ ^ 2 - f x))
    (hadd : ConvexOn ℝ W (fun x ↦ (L / 2) * ‖x‖ ^ 2 + f x))
    {a b : H} (ha : a ∈ W) (hb : b ∈ W) :
    |f a - f b - ⟪g b, a - b⟫_ℝ| ≤ (L / 2) * ‖a - b‖ ^ 2 := by
  have hq : ∀ x ∈ W, HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x :=
    fun x _ ↦ hasFDerivAt_half_norm_sq x
  rw [show (fun x : H ↦ (L / 2) * ‖x‖ ^ 2 - f x) =
    fun x ↦ L * ((1 / 2 : ℝ) * ‖x‖ ^ 2) - f x by ext x; ring] at hsub
  rw [show (fun x : H ↦ (L / 2) * ‖x‖ ^ 2 + f x) =
    fun x ↦ L * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + f x by ext x; ring] at hadd
  have hsm := (isRelativelySmoothOn_iff_convexOn_sub hWconv hq hf).mpr hsub a ha b hb
  have hwc := (isRelativelyWeaklyConvexOn_iff_convexOn_add hWconv hq hf).mpr hadd a ha b hb
  rw [(hf b hb).fderiv, innerSL_apply_apply, bregmanDivergence_half_norm_sq] at hsm hwc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma inner_sub_grad_le_of_twoSided {W : Set H} (hWconv : Convex ℝ W)
    {L : ℝ} {f : H → ℝ} {g : H → H} (hf : ∀ x ∈ W, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hsub : ConvexOn ℝ W (fun x ↦ (L / 2) * ‖x‖ ^ 2 - f x))
    (hadd : ConvexOn ℝ W (fun x ↦ (L / 2) * ‖x‖ ^ 2 + f x))
    {x y z w : H} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (hw : w ∈ W) :
    ⟪g x - g y, z - w⟫_ℝ ≤
      (L / 2) * (‖z - y‖ ^ 2 + ‖z - x‖ ^ 2 + ‖w - x‖ ^ 2 + ‖w - y‖ ^ 2) := by
  have hzy := (abs_le.mp (abs_taylor_le_of_twoSided_quadratic_convexOn hWconv hf hsub hadd hz hy)).2
  have hzx := (abs_le.mp (abs_taylor_le_of_twoSided_quadratic_convexOn hWconv hf hsub hadd hz hx)).1
  have hwx := (abs_le.mp (abs_taylor_le_of_twoSided_quadratic_convexOn hWconv hf hsub hadd hw hx)).2
  have hwy := (abs_le.mp (abs_taylor_le_of_twoSided_quadratic_convexOn hWconv hf hsub hadd hw hy)).1
  have hlin : ⟪g x - g y, z - w⟫_ℝ =
      ⟪g x, z - x⟫_ℝ - ⟪g x, w - x⟫_ℝ + ⟪g y, w - y⟫_ℝ - ⟪g y, z - y⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  linarith

private lemma norm_sub_grad_le_of_close {W K : Set H} (hWconv : Convex ℝ W)
    {L δ : ℝ} (hL : 0 ≤ L) (hδpos : 0 < δ) (hδsub : Metric.cthickening δ K ⊆ W)
    {f : H → ℝ} {g : H → H} (hf : ∀ x ∈ W, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hsub : ConvexOn ℝ W (fun x ↦ (L / 2) * ‖x‖ ^ 2 - f x))
    (hadd : ConvexOn ℝ W (fun x ↦ (L / 2) * ‖x‖ ^ 2 + f x))
    (hKconv : Convex ℝ K) {x y : H} (hx : x ∈ K) (hy : y ∈ K) (hxy : ‖x - y‖ ≤ δ) :
    ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  by_cases hgd : g x - g y = 0
  · rw [hgd, norm_zero]; exact mul_nonneg hL (norm_nonneg _)
  have hgd_pos : 0 < ‖g x - g y‖ := norm_pos_iff.mpr hgd
  set m : H := (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y
  have hmK : m ∈ K := hKconv hx hy (by positivity) (by positivity) (by norm_num)
  set r : ℝ := ‖x - y‖ / 2
  set u : H := r • (‖g x - g y‖⁻¹ • (g x - g y))
  have hu_norm : ‖u‖ = r := by
    simp only [u, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r),
      Real.norm_of_nonneg (inv_nonneg.mpr hgd_pos.le), inv_mul_cancel₀ hgd_pos.ne', mul_one]
  set z : H := m + u; set w : H := m - u
  have hzW : z ∈ W := hδsub (Metric.mem_cthickening_of_dist_le z m δ K hmK (by
    rw [dist_eq_norm, show z - m = u by simp only [z]; abel, hu_norm]
    dsimp only [r]; linarith [norm_nonneg (x - y)]))
  have hwW : w ∈ W := hδsub (Metric.mem_cthickening_of_dist_le w m δ K hmK (by
    rw [dist_eq_norm, show w - m = -u by simp only [w]; abel, norm_neg, hu_norm]
    dsimp only [r]; linarith [norm_nonneg (x - y)]))
  have hxW : x ∈ W := hδsub (Metric.mem_cthickening_of_dist_le x x δ K hx (by simp [hδpos.le]))
  have hyW : y ∈ W := hδsub (Metric.mem_cthickening_of_dist_le y y δ K hy (by simp [hδpos.le]))
  have hineq := inner_sub_grad_le_of_twoSided hWconv hf hsub hadd hxW hyW hzW hwW
  have hlhs : ⟪g x - g y, z - w⟫_ℝ = ‖x - y‖ * ‖g x - g y‖ := by
    rw [show z - w = (2 : ℝ) • u by simp only [z, w]; module, inner_smul_right]
    simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, r]; field_simp [hgd_pos.ne']
  have hmx : ‖m - x‖ = r := by
    rw [show m - x = (-2⁻¹ : ℝ) • (x - y) by simp only [m]; module, norm_smul,
      Real.norm_of_nonpos (by norm_num : (-2⁻¹ : ℝ) ≤ 0)]; dsimp only [r]; ring
  have hmy : ‖m - y‖ = r := by
    rw [show m - y = (2⁻¹ : ℝ) • (x - y) by simp only [m]; module, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]; dsimp only [r]; ring
  have hnorm_sum : ‖z - y‖ ^ 2 + ‖z - x‖ ^ 2 + ‖w - x‖ ^ 2 + ‖w - y‖ ^ 2 = 2 * ‖x - y‖ ^ 2 := by
    rw [show z - y = (m - y) + u by simp only [z]; abel,
      show w - y = (m - y) - u by simp only [w]; abel,
      show z - x = (m - x) + u by simp only [z]; abel,
      show w - x = (m - x) - u by simp only [w]; abel,
      norm_add_sq_real (m - y) u, norm_sub_sq_real (m - y) u,
      norm_add_sq_real (m - x) u, norm_sub_sq_real (m - x) u, hmx, hmy, hu_norm]
    dsimp only [r]; ring
  rw [hlhs, hnorm_sum] at hineq
  by_cases hxy0 : ‖x - y‖ = 0
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hxy0)
    subst hxy; exact absurd (sub_self (g x)) hgd
  · exact le_of_mul_le_mul_left (by linarith : ‖x - y‖ * ‖g x - g y‖ ≤ ‖x - y‖ * (L * ‖x - y‖))
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy0))

/-- **Elementary Hessian-free local Lipschitz gradient theorem**: if `W` is open and convex,
`K ⊆ W` is compact and convex, `f : H → ℝ` has gradient `g` on `W`, `0 ≤ L`, and both
`(L / 2) * ‖·‖ ^ 2 - f` and `(L / 2) * ‖·‖ ^ 2 + f` are convex on `W`, then `g` is `L`-Lipschitz
on `K`: `‖g x - g y‖ ≤ L * ‖x - y‖` for all `x, y ∈ K`. -/
theorem norm_sub_le_of_twoSided_quadratic_convexOn {W K : Set H} (hWopen : IsOpen W)
    (hWconv : Convex ℝ W) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (hKW : K ⊆ W)
    {L : ℝ} (hL : 0 ≤ L) {f : H → ℝ} {g : H → H}
    (hf : ∀ x ∈ W, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hsub : ConvexOn ℝ W (fun x ↦ (L / 2) * ‖x‖ ^ 2 - f x))
    (hadd : ConvexOn ℝ W (fun x ↦ (L / 2) * ‖x‖ ^ 2 + f x))
    {x y : H} (hx : x ∈ K) (hy : y ∈ K) :
    ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨δ, hδpos, hδsub⟩ := hKcomp.exists_cthickening_subset_open hWopen hKW
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x - y‖ / δ)
  have hNpos : 0 < N := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hN
    linarith [div_nonneg (norm_nonneg (x - y)) hδpos.le]
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hstep_le : ‖x - y‖ / (N : ℝ) ≤ δ :=
    (div_le_iff₀ hNr).mpr (by linarith [(div_lt_iff₀ hδpos).mp hN])
  let p : ℕ → H := fun k ↦ y + ((k : ℝ) / (N : ℝ)) • (x - y)
  have hp_mem : ∀ k ≤ N, p k ∈ K := fun k hk ↦
    hKconv.add_smul_sub_mem hy hx ⟨div_nonneg (Nat.cast_nonneg k) hNr.le,
      (div_le_one hNr).mpr (Nat.cast_le.mpr hk)⟩
  have hstep : ∀ k < N, ‖g (p (k + 1)) - g (p k)‖ ≤ L * (‖x - y‖ / (N : ℝ)) := fun k hk ↦ by
    have hdiff : p (k + 1) - p k = ((1 : ℝ) / (N : ℝ)) • (x - y) := by
      simp only [p, Nat.cast_add, Nat.cast_one]
      rw [show y + (((k : ℝ) + 1) / (N : ℝ)) • (x - y) - (y + ((k : ℝ) / (N : ℝ)) • (x - y)) =
        (((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ)) • (x - y) by module]
      congr 1; ring
    have hnorm_diff : ‖p (k + 1) - p k‖ = ‖x - y‖ / (N : ℝ) := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    simpa only [hnorm_diff] using norm_sub_grad_le_of_close hWconv hL hδpos hδsub hf hsub hadd
      hKconv (hp_mem (k + 1) hk) (hp_mem k hk.le) (hnorm_diff.trans_le hstep_le)
  have htel : g x - g y = ∑ k ∈ Finset.range N, (g (p (k + 1)) - g (p k)) := by
    rw [Finset.sum_range_sub (fun k ↦ g (p k)) N]
    simp only [p, div_self hNr.ne', one_smul, add_sub_cancel, Nat.cast_zero, zero_div, zero_smul,
      add_zero]
  calc
    ‖g x - g y‖ = ‖∑ k ∈ Finset.range N, (g (p (k + 1)) - g (p k))‖ := by rw [htel]
    _ ≤ ∑ k ∈ Finset.range N, ‖g (p (k + 1)) - g (p k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, L * (‖x - y‖ / (N : ℝ)) :=
        Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
    _ = (N : ℝ) * (L * (‖x - y‖ / (N : ℝ))) := by simp
    _ = L * ‖x - y‖ := by field_simp [hNr.ne']

private lemma exists_open_convex_hessian_bound {U K : Set H}
    (hUopen : IsOpen U) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (hKU : K ⊆ U)
    {φ : H → ℝ} (hφC2 : ContDiffOn ℝ 2 φ U) :
    ∃ (W : Set H) (M_φ : ℝ),
      IsOpen W ∧ Convex ℝ W ∧ K ⊆ W ∧ W ⊆ U ∧ 0 ≤ M_φ ∧
      ∀ z ∈ W, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M_φ := by
  have hcont2 : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) U := fun z hz ↦
    (((hφC2.contDiffAt (hUopen.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hloc : ∀ x ∈ K, ∃ r > 0, ∃ M ≥ 0, Metric.ball x r ⊆ U ∧
      ∀ z ∈ Metric.ball x r, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M := by
    intro x hx
    have hcont_at : ContinuousAt (fun z ↦ ‖fderiv ℝ (fderiv ℝ φ) z‖) x :=
      (hcont2.continuousAt (hUopen.mem_nhds (hKU hx))).norm
    have hnhds : {z : H | ‖fderiv ℝ (fderiv ℝ φ) z‖ < ‖fderiv ℝ (fderiv ℝ φ) x‖ + 1} ∩ U ∈ 𝓝 x :=
      Filter.inter_mem (hcont_at.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)))
        (hUopen.mem_nhds (hKU hx))
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨r, hrpos, ‖fderiv ℝ (fderiv ℝ φ) x‖ + 1, by positivity,
      hrsub.trans inter_subset_right, fun z hz ↦ (hrsub hz).1.le⟩
  choose r hrpos M hMnn hrU hrM using fun x (hx : x ∈ K) ↦ hloc x hx
  have hcover : K ⊆ ⋃ x : K, Metric.ball (x : H) (r x.val x.property / 2) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrpos x hx))⟩
  obtain ⟨t, ht⟩ :=
      hKcomp.elim_finite_subcover (fun x : K ↦ Metric.ball (x : H) (r x.val x.property / 2))
    (fun _ ↦ Metric.isOpen_ball) hcover
  rcases t.eq_empty_or_nonempty with hte | htne
  · have hKe : K = ∅ := eq_empty_of_subset ht (by simp [hte])
    subst hKe
    exact ⟨∅, 0, isOpen_empty, convex_empty, Subset.rfl, empty_subset U, le_rfl,
      fun _ hz ↦ False.elim hz⟩
  obtain ⟨x₀, hx₀t⟩ := htne
  let r₀ : ℝ := t.inf' ⟨x₀, hx₀t⟩ (fun x : K ↦ r x.val x.property / 2)
  have hr₀_pos : 0 < r₀ :=
      (Finset.lt_inf'_iff ⟨x₀, hx₀t⟩).mpr fun x _ ↦ half_pos (hrpos x.val x.property)
  let M₀ : ℝ := t.sup' ⟨x₀, hx₀t⟩ (fun x : K ↦ M x.val x.property)
  have hM₀_nn : 0 ≤ M₀ :=
      (hMnn x₀.val x₀.property).trans (Finset.le_sup' (fun x : K ↦ M x.val x.property) hx₀t)
  refine ⟨Metric.thickening r₀ K, M₀, Metric.isOpen_thickening, hKconv.thickening r₀,
    Metric.self_subset_thickening hr₀_pos K, ?_, hM₀_nn, ?_⟩
  all_goals
    intro z hz
    obtain ⟨y, hyK, hyz⟩ := Metric.mem_thickening_iff.mp hz
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht hyK)
    have hrle : r₀ ≤ r x.val x.property / 2 :=
        Finset.inf'_le (fun p : K ↦ r p.val p.property / 2) hxt
    have hzx : z ∈ Metric.ball (x : H) (r x.val x.property) := by
      rw [Metric.mem_ball] at hyx ⊢
      linarith [dist_triangle z y (x : H)]
  · exact hrU x.val x.property hzx
  · exact (hrM x.val x.property z hzx).trans (Finset.le_sup' (fun p : K ↦ M p.val p.property) hxt)

private lemma local_lipschitz_from_hessian_bound_on_open {U W K : Set H}
    (hUopen : IsOpen U) (hWopen : IsOpen W) (hWconv : Convex ℝ W) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) (hKW : K ⊆ W) (hWU : W ⊆ U)
    {φ f : H → ℝ} {g : H → H} {μ Lpos Lneg M_φ : ℝ}
    (hφC2 : ContDiffOn ℝ 2 φ U) (hφsc : StrongConvexOn U μ φ) (hμ : 0 ≤ μ)
    (hf : ∀ x ∈ U, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hsub : ConvexOn ℝ U (fun x ↦ Lpos * φ x - f x))
    (hadd : ConvexOn ℝ U (fun x ↦ Lneg * φ x + f x))
    (hMnn : 0 ≤ M_φ) (hMbd : ∀ z ∈ W, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M_φ) :
    ConvexOn ℝ W (fun x ↦ (M_φ / 2) * ‖x‖ ^ 2 - φ x) ∧
      (∀ u ∈ K, ∀ v ∈ K, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ M_φ * ‖u - v‖) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ (M_φ * max (max Lpos Lneg) 0) * ‖x - y‖) := by
  have hφ_diff : ∀ x ∈ W, HasFDerivAt φ (fderiv ℝ φ x) x := fun x hx ↦
    ((hφC2.contDiffAt (hUopen.mem_nhds (hWU hx))).differentiableAt (by norm_num)).hasFDerivAt
  have hφ_conv_W : ConvexOn ℝ W φ := (strongConvexOn_zero.mp (hφsc.mono hμ)).subset hWU hWconv
  have hφ_sub_conv : ConvexOn ℝ W (fun x ↦ (M_φ / 2) * ‖x‖ ^ 2 - φ x) := by
    have hfun : (fun x : H ↦ (M_φ / 2) * ‖x‖ ^ 2 - φ x) =
        fun x ↦ M_φ * ((1 / 2 : ℝ) * ‖x‖ ^ 2) - φ x := by ext x; ring
    rw [hfun, ← isRelativelySmoothOn_iff_convexOn_sub hWconv
      (fun x _ ↦ hasFDerivAt_half_norm_sq x) hφ_diff]
    intro x hx y hy
    have htay := Convex.norm_taylorRemainder_le_of_convex hUopen hφC2 hWconv hWU hMbd hx hy
    rw [Convex.taylorRemainder_def, Real.norm_eq_abs] at htay
    rw [bregmanDivergence_half_norm_sq]
    linarith [(abs_le.mp htay).2]
  have hφ_lip : ∀ u ∈ K, ∀ v ∈ K, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ M_φ * ‖u - v‖ :=
    fun u hu v hv ↦ by
    have hdf_diff : ∀ z ∈ W, HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) z := fun z hz ↦
      (((hφC2.contDiffAt (hUopen.mem_nhds (hWU hz))).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    simpa only [mul_comm] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ φ) (f' := fun z ↦ fderiv ℝ (fderiv ℝ φ) z)
      (fun z hz ↦ (hdf_diff z hz).hasFDerivWithinAt) hMbd hWconv (hKW hv) (hKW hu)
  set L0 : ℝ := max (max Lpos Lneg) 0
  set Lf : ℝ := M_φ * L0
  have hL0_nn : 0 ≤ L0 := le_max_right _ _
  have hcomb : ∀ (c : ℝ) (s : ℝ → ℝ), c ≤ L0 → ConvexOn ℝ W (fun x ↦ c * φ x + s (f x)) →
      ConvexOn ℝ W (fun x ↦ (Lf / 2) * ‖x‖ ^ 2 + s (f x)) := by
    intro c s hc hcs
    convert ((hφ_sub_conv.smul hL0_nn).add (hφ_conv_W.smul (sub_nonneg.mpr hc))).add hcs using 1
    ext x; simp only [Pi.add_apply, Lf]; ring
  have hf_sub_W : ConvexOn ℝ W (fun x ↦ (Lf / 2) * ‖x‖ ^ 2 - f x) := by
    simpa only [sub_eq_add_neg] using hcomb Lpos (-·)
      ((le_max_left Lpos Lneg).trans (le_max_left _ 0))
      (by simpa only [sub_eq_add_neg] using hsub.subset hWU hWconv)
  have hf_add_W : ConvexOn ℝ W (fun x ↦ (Lf / 2) * ‖x‖ ^ 2 + f x) :=
    hcomb Lneg id ((le_max_right Lpos Lneg).trans (le_max_left _ 0)) (hadd.subset hWU hWconv)
  exact ⟨hφ_sub_conv, hφ_lip, fun x hx y hy ↦
    norm_sub_le_of_twoSided_quadratic_convexOn hWopen hWconv hKcomp hKconv hKW
      (mul_nonneg hMnn hL0_nn) (fun z hz ↦ hf z (hWU hz)) hf_sub_W hf_add_W hx hy⟩

/-- **Local Lipschitz gradient from two-sided relative smoothness with a `C²` reference kernel**
(general real Hilbert space `H`): given an open set `U`, a compact convex subset `K ⊆ U`, a `C²`
reference potential `φ` on `U` with `StrongConvexOn U μ φ` (`0 ≤ μ`), and `f` with gradient `g` on
`U` satisfying both `ConvexOn ℝ U (fun x ↦ Lpos * φ x - f x)` and
`ConvexOn ℝ U (fun x ↦ Lneg * φ x + f x)`, there exist an open convex neighborhood `W` with
`K ⊆ W ⊆ U` and a nonnegative Hessian bound `M_φ ≥ 0` on `W` such that
`(M_φ / 2) * ‖·‖ ^ 2 - φ` is convex on `W`, `fderiv ℝ φ` is `M_φ`-Lipschitz on `K`, and `g` is
`(M_φ * max (max Lpos Lneg) 0)`-Lipschitz on `K`. -/
theorem exists_lipschitz_grad_of_twoSided_relativeSmoothOn {U K : Set H}
    (hUopen : IsOpen U) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (hKU : K ⊆ U)
    {φ f : H → ℝ} {g : H → H} {μ Lpos Lneg : ℝ}
    (hφC2 : ContDiffOn ℝ 2 φ U) (hφsc : StrongConvexOn U μ φ) (hμ : 0 ≤ μ)
    (hf : ∀ x ∈ U, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hsub : ConvexOn ℝ U (fun x ↦ Lpos * φ x - f x))
    (hadd : ConvexOn ℝ U (fun x ↦ Lneg * φ x + f x)) :
    ∃ (W : Set H) (M_φ : ℝ),
      IsOpen W ∧ Convex ℝ W ∧ K ⊆ W ∧ W ⊆ U ∧ 0 ≤ M_φ ∧
      (∀ z ∈ W, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M_φ) ∧
      ConvexOn ℝ W (fun x ↦ (M_φ / 2) * ‖x‖ ^ 2 - φ x) ∧
      (∀ u ∈ K, ∀ v ∈ K, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ M_φ * ‖u - v‖) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ (M_φ * max (max Lpos Lneg) 0) * ‖x - y‖) := by
  obtain ⟨W, M_φ, hWopen, hWconv, hKW, hWU, hMnn, hMbd⟩ :=
    exists_open_convex_hessian_bound hUopen hKcomp hKconv hKU hφC2
  obtain ⟨hφ_sub, hφ_lip, hf_lip⟩ :=
    local_lipschitz_from_hessian_bound_on_open hUopen hWopen hWconv hKcomp hKconv hKW hWU
      hφC2 hφsc hμ hf hsub hadd hMnn hMbd
  exact ⟨W, M_φ, hWopen, hWconv, hKW, hWU, hMnn, hMbd, hφ_sub, hφ_lip, hf_lip⟩

/-- **Finite-dimensional compact-neighborhood form** of
`exists_lipschitz_grad_of_twoSided_relativeSmoothOn`: when `[FiniteDimensional ℝ H]`, the closed
thickening `Q` is compact and convex with `K ⊆ interior Q ⊆ Q ⊆ U`, and the Hessian bound `M_φ ≥ 0`
holds on all of `Q`, yielding convexity of `(M_φ / 2) * ‖·‖ ^ 2 - φ` on `interior Q` and Lipschitz
gradients of `φ` and `f` on `K`. -/
theorem exists_compact_convex_and_lipschitz_grad_of_twoSided_relativeSmoothOn
    [FiniteDimensional ℝ H] {U K : Set H}
    (hUopen : IsOpen U) (hUconv : Convex ℝ U) (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hKU : K ⊆ U) {φ f : H → ℝ} {g : H → H} {μ Lpos Lneg : ℝ}
    (hφC2 : ContDiffOn ℝ 2 φ U) (hφsc : StrongConvexOn U μ φ) (hμ : 0 ≤ μ)
    (hf : ∀ x ∈ U, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hsub : ConvexOn ℝ U (fun x ↦ Lpos * φ x - f x))
    (hadd : ConvexOn ℝ U (fun x ↦ Lneg * φ x + f x)) :
    ∃ (Q : Set H) (M_φ : ℝ),
      IsCompact Q ∧ Convex ℝ Q ∧ K ⊆ interior Q ∧ Q ⊆ U ∧ 0 ≤ M_φ ∧
      (∀ z ∈ Q, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M_φ) ∧
      ConvexOn ℝ (interior Q) (fun x ↦ (M_φ / 2) * ‖x‖ ^ 2 - φ x) ∧
      (∀ u ∈ K, ∀ v ∈ K, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ M_φ * ‖u - v‖) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ (M_φ * max (max Lpos Lneg) 0) * ‖x - y‖) := by
  obtain ⟨K₁, hK₁comp, -, hK₁conv, hKK₁, -, δ, hδpos, hδK₁U, -⟩ :=
    Convex.exists_compact_convex_and_cthickening_subset hKcomp hUopen hUconv hKU
  let Q : Set H := closure (Metric.thickening (δ / 2) K₁)
  have hQ_sub_cthick : Q ⊆ Metric.cthickening (δ / 2) K₁ :=
    Metric.closure_thickening_subset_cthickening (δ / 2) K₁
  have hQsub : Q ⊆ U :=
    hQ_sub_cthick.trans ((Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) K₁).trans hδK₁U)
  have hQconv : Convex ℝ Q := (hK₁conv.thickening (δ / 2)).closure
  have hQcomp : IsCompact Q :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((hK₁comp.isBounded.cthickening).subset hQ_sub_cthick)
  have hK_intQ : K ⊆ interior Q :=
    hKK₁.trans ((Metric.self_subset_thickening (half_pos hδpos) K₁).trans
      (interior_maximal subset_closure Metric.isOpen_thickening))
  have hcont2 : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) Q := fun z hz ↦
    (((hφC2.contDiffAt (hUopen.mem_nhds (hQsub hz))).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hQcomp.exists_bound_of_continuousOn hcont2
  set M_φ : ℝ := max C 0
  have hMnn : 0 ≤ M_φ := le_max_right C 0
  have hMbdQ : ∀ z ∈ Q, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M_φ := fun z hz ↦
    (hC z hz).trans (le_max_left C 0)
  obtain ⟨hφ_sub, hφ_lip, hf_lip⟩ :=
    local_lipschitz_from_hessian_bound_on_open hUopen isOpen_interior hQconv.interior
      hKcomp hKconv hK_intQ (interior_subset.trans hQsub) hφC2 hφsc hμ hf hsub hadd hMnn
      (fun z hz ↦ hMbdQ z (interior_subset hz))
  exact ⟨Q, M_φ, hQcomp, hQconv, hK_intQ, hQsub, hMnn, hMbdQ, hφ_sub, hφ_lip, hf_lip⟩

/-- **Uniform Bregman divergence bound on compact sets**: if `φ : E → ℝ` is `C¹` on an open set
`U` containing a compact set `K`, then `bregmanDivergence φ u v` is uniformly bounded above on
`K × K` by a nonnegative constant `D_K`. -/
theorem exists_bregmanDivergence_le_on_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U K : Set E} (hUopen : IsOpen U) (hKcomp : IsCompact K) (hKU : K ⊆ U)
    {φ : E → ℝ} (hφC1 : ContDiffOn ℝ 1 φ U) :
    ∃ D_K ≥ 0, ∀ u ∈ K, ∀ v ∈ K, bregmanDivergence φ u v ≤ D_K := by
  have hcont_φ : ContinuousOn φ K := hφC1.continuousOn.mono hKU
  have hcont_df : ContinuousOn (fderiv ℝ φ) K := fun v hv ↦
    ((hφC1.contDiffAt (hUopen.mem_nhds (hKU hv))).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hcont_D : ContinuousOn (fun p : E × E ↦ bregmanDivergence φ p.1 p.2) (K ×ˢ K) := by
    have h1 : ContinuousOn (fun p : E × E ↦ φ p.1 - φ p.2) (K ×ˢ K) :=
      (hcont_φ.comp continuousOn_fst fun p (hp : p ∈ K ×ˢ K) ↦ hp.1).sub
        (hcont_φ.comp continuousOn_snd fun p (hp : p ∈ K ×ˢ K) ↦ hp.2)
    have h2 : ContinuousOn (fun p : E × E ↦ fderiv ℝ φ p.2 (p.1 - p.2)) (K ×ˢ K) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hcont_df.comp continuousOn_snd fun p (hp : p ∈ K ×ˢ K) ↦ hp.2).prodMk
          (continuousOn_fst.sub continuousOn_snd))
    convert h1.sub h2 using 1
    ext p; rw [bregmanDivergence_def]; rfl
  obtain ⟨C, hC⟩ := (hKcomp.prod hKcomp).exists_bound_of_continuousOn hcont_D
  refine ⟨max C 0, le_max_right _ _, fun u hu v hv ↦ ?_⟩
  have hle := hC (u, v) ⟨hu, hv⟩
  rw [Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans (hle.trans (le_max_left _ _))

end LocalLipschitzGradient

/-! ### Strongly convex composite error bounds and proximal-gradient mapping bounds -/

section CompositeErrorAndGradMapping

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Strongly convex composite error bound (finite sum of regularizers)**: if `h : H → ℝ` is
`m`-strongly convex on a convex set `K` with gradient `gh`, and `uStar ∈ K` satisfies the
composite stationarity equation `gh uStar + ∑ i, ξStar i = 0` with `ξStar i ∈ ∂(r i)(uStar)`, then
for any `v ∈ K` and any `ξ i ∈ ∂(r i)(v)`, `m * ‖v - uStar‖ ≤ ‖gh v + ∑ i, ξ i‖`. -/
theorem mul_norm_sub_le_norm_add_sum_subdifferential {ι : Type*} [Fintype ι] {K : Set H}
    (hK : Convex ℝ K) {h : H → ℝ} {gh : H → H} {m : ℝ}
    (hh : ∀ x ∈ K, HasFDerivAt h (innerSL ℝ (gh x)) x) (hsc : StrongConvexOn K m h)
    {r : ι → H → EReal} {uStar : H} {ξStar : ι → H} (huStar : uStar ∈ K)
    (hξStar : ∀ i, ξStar i ∈ TauCeti.subdifferential (innerₗ H) (r i) uStar)
    (hstat : gh uStar + ∑ i, ξStar i = 0)
    {v : H} {ξ : ι → H} (hv : v ∈ K)
    (hξ : ∀ i, ξ i ∈ TauCeti.subdifferential (innerₗ H) (r i) v) :
    m * ‖v - uStar‖ ≤ ‖gh v + ∑ i, ξ i‖ := by
  have hmono_h := (strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt hK
    (fun x hx ↦ (hh x hx).hasFDerivWithinAt)).mp hsc v hv uStar huStar
  simp only [sub_apply, innerSL_apply_apply, ← inner_sub_left] at hmono_h
  have hmono_r : ∀ i : ι, 0 ≤ ⟪ξ i - ξStar i, v - uStar⟫_ℝ := fun i ↦ by
    have hle := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) (hξStar i) (hξ i)
    simp only [innerₗ_apply_apply] at hle
    rw [real_inner_comm (ξ i) (v - uStar), real_inner_comm (ξStar i) (v - uStar)] at hle
    rw [inner_sub_left]; linarith
  have hmono_sum : 0 ≤ ⟪(∑ i, ξ i) - ∑ i, ξStar i, v - uStar⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, sum_inner]
    exact Finset.sum_nonneg fun i _ ↦ hmono_r i
  have hcomb : m * ‖v - uStar‖ ^ 2 ≤ ⟪gh v + ∑ i, ξ i, v - uStar⟫_ℝ := by
    have hdiff : gh v + ∑ i, ξ i = (gh v - gh uStar) + ((∑ i, ξ i) - ∑ i, ξStar i) := by
      calc gh v + ∑ i, ξ i = (gh v + ∑ i, ξ i) - (gh uStar + ∑ i, ξStar i) := by
            rw [hstat, sub_zero]
        _ = (gh v - gh uStar) + ((∑ i, ξ i) - ∑ i, ξStar i) := by abel
    rw [hdiff, inner_add_left]; linarith
  have hcs : m * ‖v - uStar‖ ^ 2 ≤ ‖gh v + ∑ i, ξ i‖ * ‖v - uStar‖ :=
    hcomb.trans (real_inner_le_norm _ _)
  by_cases h0 : ‖v - uStar‖ = 0
  · rw [h0, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right
      (by nlinarith : (m * ‖v - uStar‖) * ‖v - uStar‖ ≤ ‖gh v + ∑ i, ξ i‖ * ‖v - uStar‖)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- **Strongly convex composite error bound (single regularizer)**: specialization of
`mul_norm_sub_le_norm_add_sum_subdifferential` to a single nonsmooth regularizer `r : H → EReal`. -/
theorem mul_norm_sub_le_norm_add_subdifferential {K : Set H} (hK : Convex ℝ K) {h : H → ℝ}
    {gh : H → H} {m : ℝ} (hh : ∀ x ∈ K, HasFDerivAt h (innerSL ℝ (gh x)) x)
    (hsc : StrongConvexOn K m h) {r : H → EReal} {uStar ξStar : H} (huStar : uStar ∈ K)
    (hξStar : ξStar ∈ TauCeti.subdifferential (innerₗ H) r uStar) (hstat : gh uStar + ξStar = 0)
    {v ξ : H} (hv : v ∈ K) (hξ : ξ ∈ TauCeti.subdifferential (innerₗ H) r v) :
    m * ‖v - uStar‖ ≤ ‖gh v + ξ‖ := by
  simpa using mul_norm_sub_le_norm_add_sum_subdifferential (ι := Unit) hK hh hsc
    (r := fun _ ↦ r) huStar (fun _ ↦ hξStar) (by simpa using hstat) hv (fun _ ↦ hξ)

section CompleteGradMapping

variable [CompleteSpace H]

/-- **Lipschitz continuity of the Euclidean proximal-gradient mapping**: if `r : H → EReal` is
proper, lower semicontinuous, with convex real epigraph, `0 < γ`, and `g : H → H` is `L`-Lipschitz
on `K`, then for all `x, y ∈ K`,
`‖gradMapping g r γ x - gradMapping g r γ y‖ ≤ (2 / (γ : ℝ) + L) * ‖x - y‖`. -/
theorem norm_gradMapping_sub_le {K : Set H} {g : H → H} {r : H → EReal} {γ : ℝ≥0} {L : ℝ}
    (hr : TauCeti.IsProper r) (hlsc : LowerSemicontinuous r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hγ : 0 < γ)
    (hg : ∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ L * ‖x - y‖) {x y : H} (hx : x ∈ K) (hy : y ∈ K) :
    ‖TauCeti.gradMapping g r γ x - TauCeti.gradMapping g r γ y‖ ≤
      (2 / (γ : ℝ) + L) * ‖x - y‖ := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  rw [TauCeti.gradMapping_of_pos g r hγ x, TauCeti.gradMapping_of_pos g r hγ y, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγpos.le)]
  have hprox_lip := (TauCeti.lipschitzWith_proximalMap hr hconv hlsc hγ).dist_le_mul
    (x - (γ : ℝ) • g x) (y - (γ : ℝ) • g y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← TauCeti.proxGradStep_def] at hprox_lip
  have h1 : ‖(x - TauCeti.proxGradStep g r γ x) - (y - TauCeti.proxGradStep g r γ y)‖ ≤
      ‖x - y‖ + ‖TauCeti.proxGradStep g r γ x - TauCeti.proxGradStep g r γ y‖ := by
    rw [show (x - TauCeti.proxGradStep g r γ x) - (y - TauCeti.proxGradStep g r γ y) =
      (x - y) - (TauCeti.proxGradStep g r γ x - TauCeti.proxGradStep g r γ y) by abel]
    exact norm_sub_le _ _
  have h2 : ‖(x - (γ : ℝ) • g x) - (y - (γ : ℝ) • g y)‖ ≤ ‖x - y‖ + (γ : ℝ) * ‖g x - g y‖ := by
    rw [show (x - (γ : ℝ) • g x) - (y - (γ : ℝ) • g y) = (x - y) - (γ : ℝ) • (g x - g y) by module]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hγpos.le])
  have h3 : ‖(x - TauCeti.proxGradStep g r γ x) - (y - TauCeti.proxGradStep g r γ y)‖ ≤
      2 * ‖x - y‖ + (γ : ℝ) * (L * ‖x - y‖) := by
    linarith [mul_le_mul_of_nonneg_left (hg x hx y hy) hγpos.le]
  calc (γ : ℝ)⁻¹ * ‖(x - TauCeti.proxGradStep g r γ x) - (y - TauCeti.proxGradStep g r γ y)‖
      ≤ (γ : ℝ)⁻¹ * (2 * ‖x - y‖ + (γ : ℝ) * (L * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hγpos.le)
    _ = (2 / (γ : ℝ) + L) * ‖x - y‖ := by field_simp [hγpos.ne']

/-- **Subgradient upper bound on the Euclidean proximal-gradient mapping**: for proper lower
semicontinuous `r : H → EReal` with convex real epigraph, `0 < γ`, any `u : H`, and any
`w ∈ subdifferential (innerₗ H) r u`, `‖gradMapping g r γ u‖ ≤ ‖g u + w‖`. -/
theorem norm_gradMapping_le_norm_add {g : H → H} {r : H → EReal} {γ : ℝ≥0}
    (hr : TauCeti.IsProper r) (hlsc : LowerSemicontinuous r)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ p.2}) (hγ : 0 < γ)
    {u w : H} (hw : w ∈ TauCeti.subdifferential (innerₗ H) r u) :
    ‖TauCeti.gradMapping g r γ u‖ ≤ ‖g u + w‖ := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have hfp : u = TauCeti.proximalMap r γ (u + (γ : ℝ) • w) := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr hconv hlsc hγ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hr hconv hγ]
    simpa [add_sub_cancel_left, inv_smul_smul₀ hγpos.ne'] using hw
  rw [TauCeti.gradMapping_of_pos g r hγ u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγpos.le),
    TauCeti.proxGradStep_def]
  have hlip := (TauCeti.lipschitzWith_proximalMap hr hconv hlsc hγ).dist_le_mul
    (u + (γ : ℝ) • w) (u - (γ : ℝ) • g u)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  rw [← hfp, show (u + (γ : ℝ) • w) - (u - (γ : ℝ) • g u) = (γ : ℝ) • (g u + w) by module,
    norm_smul, Real.norm_of_nonneg hγpos.le] at hlip
  calc (γ : ℝ)⁻¹ * ‖u - TauCeti.proximalMap r γ (u - (γ : ℝ) • g u)‖
      ≤ (γ : ℝ)⁻¹ * ((γ : ℝ) * ‖g u + w‖) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hγpos.le)
    _ = ‖g u + w‖ := by field_simp [hγpos.ne']

end CompleteGradMapping

end CompositeErrorAndGradMapping

/-! ### Smooth quartic Bregman kernel and radial cubic mirror inverse -/

section QuarticKernelNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- The smooth quartic Bregman reference kernel `φ(x) = (1 / 4) * ‖x‖ ^ 4 + (1 / 2) * ‖x‖ ^ 2`. -/
@[expose]
noncomputable def quarticKernel (x : E) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ ^ 4 + (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `Optimization.quarticKernel`. -/
theorem quarticKernel_def (x : E) :
    quarticKernel x = (1 / 4 : ℝ) * ‖x‖ ^ 4 + (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

@[simp, grind =] theorem quarticKernel_zero : quarticKernel (0 : E) = 0 := by
  simp [quarticKernel_def]

@[simp, grind =] theorem quarticKernel_neg (x : E) : quarticKernel (-x) = quarticKernel x := by
  simp [quarticKernel_def]

variable [NormedSpace ℝ E]

/-- The gradient `∇φ(x) = (1 + ‖x‖ ^ 2) • x` of `Optimization.quarticKernel`. -/
@[expose]
noncomputable def quarticKernelGrad (x : E) : E := (1 + ‖x‖ ^ 2) • x

/-- Definitional unfolding of `Optimization.quarticKernelGrad`. -/
theorem quarticKernelGrad_def (x : E) : quarticKernelGrad x = (1 + ‖x‖ ^ 2) • x := rfl

@[simp, grind =] theorem quarticKernelGrad_zero : quarticKernelGrad (0 : E) = 0 := by
  simp [quarticKernelGrad_def]

@[simp, grind =] theorem quarticKernelGrad_neg (x : E) :
    quarticKernelGrad (-x) = -quarticKernelGrad x := by simp [quarticKernelGrad_def]

end QuarticKernelNormed

section QuarticKernelInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasFDerivAt_norm_sq_real (x : H) :
    HasFDerivAt (fun z : H ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
  ext v; simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]; norm_num

private lemma hasFDerivAt_norm_pow_four (x : H) :
    HasFDerivAt (fun z : H ↦ ‖z‖ ^ 4) ((4 * ‖x‖ ^ 2) • innerSL ℝ x) x := by
  rw [show (fun z : H ↦ ‖z‖ ^ 4) = fun z : H ↦ ‖z‖ ^ 2 * ‖z‖ ^ 2 by ext z; ring]
  convert (hasFDerivAt_norm_sq_real x).mul (hasFDerivAt_norm_sq_real x) using 1
  ext v; simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

/-- Fréchet derivative of `Optimization.quarticKernel` at `x`:
`HasFDerivAt quarticKernel (innerSL ℝ (quarticKernelGrad x)) x`. -/
theorem hasFDerivAt_quarticKernel (x : H) :
    HasFDerivAt quarticKernel (innerSL ℝ (quarticKernelGrad x)) x := by
  rw [show quarticKernel = fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4 + (1 / 2 : ℝ) * ‖z‖ ^ 2 by
    ext z; rw [quarticKernel_def]]
  convert ((hasFDerivAt_norm_pow_four x).const_mul (1 / 4 : ℝ)).add
    ((hasFDerivAt_norm_sq_real x).const_mul (1 / 2 : ℝ)) using 1
  ext v
  simp only [quarticKernelGrad_def, add_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-- `Optimization.quarticKernel` is `C^∞` (for every smoothness order `n : WithTop ℕ∞`). -/
theorem contDiff_quarticKernel {n : WithTop ℕ∞} : ContDiff ℝ n (quarticKernel : H → ℝ) := by
  have hfun : (quarticKernel : H → ℝ) =
      fun z ↦ (1 / 4 : ℝ) * (‖z‖ ^ 2) ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; rw [quarticKernel_def]; ring
  rw [hfun]
  exact (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2)).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- `Optimization.quarticKernel` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_quarticKernel : StrongConvexOn (Set.univ : Set H) 1 quarticKernel := by
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hasFDerivAt_quarticKernel x).hasFDerivWithinAt)]
  intro x _ y _
  simp only [sub_apply, innerSL_apply_apply, quarticKernelGrad_def,
    one_mul, add_smul, one_smul]
  have hinner : ⟪x + ‖x‖ ^ 2 • x, x - y⟫_ℝ - ⟪y + ‖y‖ ^ 2 • y, x - y⟫_ℝ =
      ‖x - y‖ ^ 2 +
        (‖x‖ ^ 2 * ‖x‖ ^ 2 - (‖x‖ ^ 2 + ‖y‖ ^ 2) * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 * ‖y‖ ^ 2) := by
    simp only [inner_add_left, inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    rw [norm_sub_sq_real, real_inner_comm y x]
    ring
  have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hquartic :
      0 ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 - (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [show ‖x‖ ^ 2 * ‖x‖ ^ 2 - (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 * ‖y‖ ^ 2 =
        (‖x‖ - ‖y‖) ^ 2 * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) by ring]
    exact mul_nonneg (sq_nonneg _) (by positivity)
  have hsum_nn : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
  nlinarith

private lemma existsUnique_radial_cubic {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    ∃! t : ℝ, 0 ≤ t ∧ a * t + b * t ^ 3 = r := by
  let ψ : ℝ → ℝ := fun t ↦ a * t + b * t ^ 3
  have hmono : StrictMonoOn ψ (Ici 0) := fun s hs t ht hst ↦ by
    have h1 : a * s < a * t := mul_lt_mul_of_pos_left hst ha
    have h2 : b * s ^ 3 < b * t ^ 3 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hst hs (by norm_num)) hb
    dsimp only [ψ]; linarith
  have hcont : ContinuousOn ψ (Icc 0 (r / a)) :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.pow 3))).continuousOn
  have hmem : r ∈ Icc (ψ 0) (ψ (r / a)) := by
    refine ⟨by simp [ψ, hr], ?_⟩
    dsimp only [ψ]
    have h1 : a * (r / a) = r := mul_div_cancel₀ r ha.ne'
    have h2 : 0 ≤ b * (r / a) ^ 3 := by positivity
    linarith
  obtain ⟨t, ⟨ht0, _⟩, ht_eq⟩ := intermediate_value_Icc (div_nonneg hr ha.le) hcont hmem
  refine ⟨t, ⟨ht0, ht_eq⟩, fun s ⟨hs0, hs_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact absurd (hs_eq.trans ht_eq.symm) (ne_of_lt (hmono hs0 ht0 hlt))
  · rfl
  · exact absurd (ht_eq.trans hs_eq.symm) (ne_of_lt (hmono ht0 hs0 hgt))

private lemma existsUnique_radial_cubic_vec {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : H) :
    ∃! x : H, (a + b * ‖x‖ ^ 2) • x = q := by
  obtain ⟨t, ⟨ht0, ht_eq⟩, ht_uniq⟩ := existsUnique_radial_cubic ha hb (norm_nonneg q)
  have hdenom_pos : 0 < a + b * t ^ 2 := by positivity
  refine ⟨(a + b * t ^ 2)⁻¹ • q, ?_, fun x hx ↦ ?_⟩
  · have hnorm : ‖(a + b * t ^ 2)⁻¹ • q‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdenom_pos.le), ← ht_eq,
        show a * t + b * t ^ 3 = (a + b * t ^ 2) * t by ring, inv_mul_cancel_left₀ hdenom_pos.ne']
    simp only [hnorm, smul_inv_smul₀ hdenom_pos.ne']
  · dsimp only at hx
    have hcoeff_pos : 0 < a + b * ‖x‖ ^ 2 := by positivity
    have hnorm_eq : a * ‖x‖ + b * ‖x‖ ^ 3 = ‖q‖ := by
      have hnq : ‖(a + b * ‖x‖ ^ 2) • x‖ = ‖q‖ := congrArg norm hx
      rw [norm_smul, Real.norm_of_nonneg hcoeff_pos.le] at hnq; linarith
    rw [ht_uniq ‖x‖ ⟨norm_nonneg x, hnorm_eq⟩] at hx
    exact (inv_smul_smul₀ hdenom_pos.ne' x).symm.trans (congrArg ((a + b * t ^ 2)⁻¹ • ·) hx)

/-- **Radial cubic mirror inverse for `Optimization.quarticKernelGrad`**: for every `q : H`, there
exists a unique `x : H` such that `quarticKernelGrad x = q`. -/
theorem existsUnique_quarticKernelGrad_eq (q : H) : ∃! x : H, quarticKernelGrad x = q := by
  simpa only [quarticKernelGrad_def, one_mul] using
    existsUnique_radial_cubic_vec zero_lt_one zero_lt_one q

/-- **Unique radial smoothing step for `Optimization.quarticKernel`**: for every `x, z : H` and
`0 < β`, there exists a unique `zPlus : H` solving
`zPlus - x + β • (quarticKernelGrad zPlus - quarticKernelGrad z) = 0`. -/
theorem existsUnique_quarticKernel_smoothing (x z : H) {β : ℝ} (hβ : 0 < β) :
    ∃! zPlus : H, zPlus - x + β • (quarticKernelGrad zPlus - quarticKernelGrad z) = 0 := by
  have heq : ∀ zPlus : H,
      (zPlus - x + β • (quarticKernelGrad zPlus - quarticKernelGrad z) = 0) ↔
        ((1 + β) + β * ‖zPlus‖ ^ 2) • zPlus = x + β • quarticKernelGrad z := fun zPlus ↦ by
    rw [quarticKernelGrad_def]
    constructor <;> intro h
    · calc ((1 + β) + β * ‖zPlus‖ ^ 2) • zPlus
          = (zPlus - x + β • ((1 + ‖zPlus‖ ^ 2) • zPlus - quarticKernelGrad z)) +
              (x + β • quarticKernelGrad z) := by module
        _ = x + β • quarticKernelGrad z := by rw [h, zero_add]
    · calc zPlus - x + β • ((1 + ‖zPlus‖ ^ 2) • zPlus - quarticKernelGrad z)
          = ((1 + β) + β * ‖zPlus‖ ^ 2) • zPlus - (x + β • quarticKernelGrad z) := by module
        _ = 0 := sub_eq_zero.mpr h
  simpa only [heq] using existsUnique_radial_cubic_vec (by linarith : 0 < 1 + β) hβ
    (x + β • quarticKernelGrad z)

end QuarticKernelInner

/-! ### Nontrivial positive and negative separation witnesses -/

section Witnesses

/-- **Nontrivial inner-product separation witnesses**: on any nontrivial real inner product space
`H`, `x ↦ ‖x‖ ^ 4` is `4`-relatively smooth with respect to `quarticKernel`, `x ↦ -‖x‖ ^ 4` is
`4`-relatively weakly convex with respect to `quarticKernel`, yet neither holds globally with
respect to `x ↦ (1 / 2) * ‖x‖ ^ 2` for any `L : ℝ`. -/
private theorem exists_relativeSmooth_witnesses {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    IsRelativelySmoothOn (Set.univ : Set H) 4 quarticKernel (fun x : H ↦ ‖x‖ ^ 4) ∧
    IsRelativelyWeaklyConvexOn (Set.univ : Set H) 4 quarticKernel (fun x : H ↦ -(‖x‖ ^ 4)) ∧
    (∀ L : ℝ, ¬ IsRelativelySmoothOn (Set.univ : Set H) L
      (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun x : H ↦ ‖x‖ ^ 4)) ∧
    (∀ L : ℝ, ¬ IsRelativelyWeaklyConvexOn (Set.univ : Set H) L
      (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun x : H ↦ -(‖x‖ ^ 4))) := by
  have hpos : IsRelativelySmoothOn (Set.univ : Set H) 4 quarticKernel (fun x : H ↦ ‖x‖ ^ 4) := by
    rw [isRelativelySmoothOn_iff_convexOn_sub convex_univ
      (fun x _ ↦ hasFDerivAt_quarticKernel x) (fun x _ ↦ hasFDerivAt_norm_pow_four x)]
    rw [show (fun x : H ↦ (4 : ℝ) * quarticKernel x - ‖x‖ ^ 4) =
        fun x : H ↦ (4 : ℝ) • ((1 / 2 : ℝ) * ‖x‖ ^ 2) by
      ext x; rw [quarticKernel_def]; simp only [smul_eq_mul]; ring]
    exact (strongConvexOn_zero.mp ((strongConvexOn_half_norm_sq convex_univ).mono zero_le_one)).smul
      (by norm_num : (0 : ℝ) ≤ 4)
  have hpos_wc : IsRelativelyWeaklyConvexOn (Set.univ : Set H) 4 quarticKernel
      (fun x : H ↦ -(‖x‖ ^ 4)) := by
    rw [isRelativelyWeaklyConvexOn_iff_isRelativelySmoothOn_neg]
    exact (show -(fun x : H ↦ -(‖x‖ ^ 4)) = fun x ↦ ‖x‖ ^ 4 by ext x; simp) ▸ hpos
  have hneg_sm : ∀ L : ℝ, ¬ IsRelativelySmoothOn (Set.univ : Set H) L
      (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun x : H ↦ ‖x‖ ^ 4) := fun L h ↦ by
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    set e : H := ‖u‖⁻¹ • u
    have hen : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne']
    set R : ℝ := max (|L| + 1) 1
    have hR1 : 1 ≤ R := le_max_right _ _
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hRL : L < R := lt_of_le_of_lt (le_abs_self L)
      (lt_of_lt_of_le (lt_add_one |L|) (le_max_left _ _))
    have hle := h (R • e) (Set.mem_univ _) 0 (Set.mem_univ 0)
    have hdf0 : fderiv ℝ (fun z : H ↦ ‖z‖ ^ 4) 0 = 0 := by
      simpa using (hasFDerivAt_norm_pow_four (0 : H)).fderiv
    rw [hdf0, bregmanDivergence_half_norm_sq] at hle
    simp only [zero_apply, sub_zero, norm_zero, zero_pow (by norm_num : 4 ≠ 0),
      norm_smul, Real.norm_of_nonneg hRpos.le, hen, mul_one] at hle
    have hR2 : L < R ^ 2 := lt_of_lt_of_le hRL (by nlinarith)
    nlinarith [sq_pos_of_pos hRpos]
  have hneg_wc : ∀ L : ℝ, ¬ IsRelativelyWeaklyConvexOn (Set.univ : Set H) L
      (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun x : H ↦ -(‖x‖ ^ 4)) := fun L ↦ by
    rw [isRelativelyWeaklyConvexOn_iff_isRelativelySmoothOn_neg]
    exact (show -(fun x : H ↦ -(‖x‖ ^ 4)) = fun x ↦ ‖x‖ ^ 4 by ext x; simp) ▸ hneg_sm L
  exact ⟨hpos, hpos_wc, hneg_sm, hneg_wc⟩

private lemma real_norm_pow_four_eq : (fun x : ℝ ↦ ‖x‖ ^ 4) = fun x : ℝ ↦ x ^ 4 := by
  ext x; simp [Real.norm_eq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring]; ring

private lemma real_half_norm_sq_eq :
    (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 := by
  ext x; simp [Real.norm_eq_abs]

/-- On `ℝ`, `x ↦ x ^ 4` is not globally relatively smooth with respect to `x ↦ (1 / 2) * x ^ 2`
for any `L : ℝ`. -/
theorem not_isRelativelySmoothOn_pow_four_half_sq (L : ℝ) :
    ¬ IsRelativelySmoothOn (Set.univ : Set ℝ) L
      (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (fun x : ℝ ↦ x ^ 4) := by
  rw [← real_half_norm_sq_eq, ← real_norm_pow_four_eq]
  exact (exists_relativeSmooth_witnesses (H := ℝ)).2.2.1 L

/-- On `ℝ`, `x ↦ x ^ 4` is `4`-relatively smooth with respect to `Optimization.quarticKernel`. -/
theorem isRelativelySmoothOn_pow_four_quarticKernel :
    IsRelativelySmoothOn (Set.univ : Set ℝ) 4 quarticKernel (fun x : ℝ ↦ x ^ 4) := by
  rw [← real_norm_pow_four_eq]
  exact (exists_relativeSmooth_witnesses (H := ℝ)).1

/-- On `ℝ`, `x ↦ -x ^ 4` is `4`-relatively weakly convex with respect to
`Optimization.quarticKernel`. -/
theorem isRelativelyWeaklyConvexOn_neg_pow_four_quarticKernel :
    IsRelativelyWeaklyConvexOn (Set.univ : Set ℝ) 4 quarticKernel (fun x : ℝ ↦ -(x ^ 4)) := by
  rw [show (fun x : ℝ ↦ -(x ^ 4)) = -(fun x : ℝ ↦ x ^ 4) from rfl, ← real_norm_pow_four_eq]
  exact (exists_relativeSmooth_witnesses (H := ℝ)).2.1

/-- On `ℝ`, `x ↦ -x ^ 4` is not globally relatively weakly convex with respect to
`x ↦ (1 / 2) * x ^ 2` for any `L : ℝ`. -/
theorem not_isRelativelyWeaklyConvexOn_neg_pow_four_half_sq (L : ℝ) :
    ¬ IsRelativelyWeaklyConvexOn (Set.univ : Set ℝ) L
      (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (fun x : ℝ ↦ -(x ^ 4)) := by
  rw [← real_half_norm_sq_eq, show (fun x : ℝ ↦ -(x ^ 4)) = -(fun x : ℝ ↦ x ^ 4) from rfl,
    ← real_norm_pow_four_eq]
  exact (exists_relativeSmooth_witnesses (H := ℝ)).2.2.2 L

end Witnesses

end Optimization
