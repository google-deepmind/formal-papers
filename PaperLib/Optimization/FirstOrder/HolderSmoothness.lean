/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hölder Gradient Smoothness and Inexact Quadratic Oracles

Coordinate-free theory of `(ν, M)`-Hölder gradient smoothness (`ν ∈ [0, 1]`, `M ≥ 0`) on subsets
of real inner product spaces `E`, interpolating between bounded-gradient variation (`ν = 0`) and
classical `L`-smoothness (`ν = 1`):

- Domain-restricted `(ν, M)`-Hölder curvature upper bounds (`Optimization.HasHolderCurvatureOn`)
  and `(ν, M)`-Hölder gradient continuity (`Optimization.HasHolderGradOn`), parameter monotonicity,
  domain restriction, conic/linear closure, gradient continuity for `ν > 0`, and bridges from
  `TauCeti.HasLipschitzGrad`.
- Exact `[0, 1]` segment-integration identity (`HasHolderGradOn.integral_inner_grad_sub`), the
  bridge `HasHolderGradOn.hasHolderCurvatureOn` on convex sets (valid across the entire closed
  interval `0 ≤ ν ≤ 1`, including `ν = 0`), and the two-sided Hölder Taylor sandwich
  (`HasHolderGradOn.abs_sub_sub_inner_le`).
- Nesterov's inexact quadratic oracle scale `Optimization.holderQuadraticScale`, its positivity,
  `ν = 1` specialization, monotonicity in `M`, antitonicity in `τ`, and the uniform inexact
  quadratic upper bound `HasHolderCurvatureOn.apply_le_add_inner_add_div_norm_sq`.
- The Young coupling inequality `Optimization.young_holder_sub_le` (with attained equality
  `Optimization.exists_young_holder_sub_eq`) for weakly smooth gradient-sliding analyses.
- Concrete non-vacuity and sharpness witnesses on nontrivial real inner product spaces, including
  global fractional rectified-power smooth potentials
  (`Optimization.hasHolderGradOn_max_inner_rpow`) and sharpness of `holderQuadraticScale` across
  all `ν ∈ [0, 1]` (`Optimization.exists_not_inexact_quadratic_bound_of_lt`).

## Main declarations

- **Hölder curvature & Hölder gradient continuity**: `Optimization.HasHolderCurvatureOn`,
  `Optimization.hasHolderCurvatureOn_def`, `Optimization.hasHolderCurvatureOn_iff`,
  `Optimization.HasHolderCurvatureOn.of_hasLipschitzGrad`, `Optimization.HasHolderGradOn`,
  `Optimization.hasHolderGradOn_def`, `Optimization.hasHolderGradOn_iff`,
  `Optimization.HasHolderGradOn.of_hasLipschitzGrad`,
  `Optimization.HasHolderGradOn.continuousOn_grad`.
- **Segment integration & convex bridge**:
  `Optimization.HasHolderGradOn.intervalIntegrable_inner_grad_sub`,
  `Optimization.HasHolderGradOn.integral_inner_grad_sub`,
  `Optimization.HasHolderGradOn.hasHolderCurvatureOn`,
  `Optimization.HasHolderGradOn.abs_sub_sub_inner_le`.
- **Inexact quadratic oracle scale & Young coupling**: `Optimization.holderQuadraticScale`,
  `Optimization.holderQuadraticScale_def`, `Optimization.holderQuadraticScale_one`,
  `Optimization.holderQuadraticScale_zero_const`, `Optimization.holderQuadraticScale_nonneg`,
  `Optimization.holderQuadraticScale_pos`, `Optimization.holderQuadraticScale_mono_const`,
  `Optimization.holderQuadraticScale_antitone_tau`,
  `Optimization.HasHolderCurvatureOn.apply_le_add_inner_add_div_norm_sq`,
  `Optimization.HasHolderGradOn.apply_le_add_inner_add_div_norm_sq`,
  `Optimization.young_holder_sub_le`, `Optimization.exists_young_holder_sub_eq`.
- **Non-vacuity & sharpness witnesses**: `Optimization.hasHolderGradOn_half_norm_sq`,
  `Optimization.hasHolderCurvatureOn_half_norm_sq`,
  `Optimization.not_hasHolderCurvatureOn_half_norm_sq_of_lt`,
  `Optimization.exists_not_hasHolderCurvatureOn_of_lt`,
  `Optimization.hasHolderGradOn_max_inner_rpow`,
  `Optimization.exists_not_inexact_quadratic_bound_of_lt`.

## References

* Yuyuan Ouyang, Trevor Squires, *Universal Conditional Gradient Sliding for Convex
  Optimization*, arXiv:2103.11026 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### `(ν, M)`-Hölder curvature upper bounds -/

section HolderCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Domain-restricted `(ν, M)`-Hölder curvature upper bound on `X : Set E`: `0 ≤ ν ≤ 1`, `0 ≤ M`,
`f` has Fréchet derivative `innerSL ℝ (g x)` at every `x ∈ X`, and
`f y ≤ f x + ⟪g x, y - x⟫_ℝ + (M / (1 + ν)) * ‖x - y‖ ^ (1 + ν)` for all `x, y ∈ X`. -/
def HasHolderCurvatureOn (ν M : ℝ) (f : E → ℝ) (g : E → E) (X : Set E) : Prop :=
  0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪g x, y - x⟫_ℝ + (M / (1 + ν)) * ‖x - y‖ ^ (1 + ν)

/-- Definitional unfolding of `Optimization.HasHolderCurvatureOn`. -/
theorem hasHolderCurvatureOn_def (ν M : ℝ) (f : E → ℝ) (g : E → E) (X : Set E) :
    HasHolderCurvatureOn ν M f g X =
      (0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪g x, y - x⟫_ℝ + (M / (1 + ν)) * ‖x - y‖ ^ (1 + ν)) := rfl

@[simp, grind =]
theorem hasHolderCurvatureOn_iff {ν M : ℝ} {f : E → ℝ} {g : E → E} {X : Set E} :
    HasHolderCurvatureOn ν M f g X ↔
      0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪g x, y - x⟫_ℝ + (M / (1 + ν)) * ‖x - y‖ ^ (1 + ν) :=
  Iff.rfl

namespace HasHolderCurvatureOn

variable {ν M M' M₁ M₂ c : ℝ} {f f₁ f₂ : E → ℝ} {g g₁ g₂ : E → E} {X X' : Set E}

/-- The Hölder exponent `ν` is nonnegative. -/
theorem nu_nonneg (h : HasHolderCurvatureOn ν M f g X) : 0 ≤ ν := h.1

/-- The Hölder exponent `ν` is at most `1`. -/
theorem nu_le_one (h : HasHolderCurvatureOn ν M f g X) : ν ≤ 1 := h.2.1

/-- Strict positivity `0 < 1 + ν` of the curvature power `1 + ν`. -/
theorem one_add_nu_pos (h : HasHolderCurvatureOn ν M f g X) : 0 < 1 + ν := by
  linarith [h.nu_nonneg]

/-- The Hölder curvature constant `M` is nonnegative. -/
theorem nonneg (h : HasHolderCurvatureOn ν M f g X) : 0 ≤ M := h.2.2.1

/-- At every `x ∈ X`, `f` has Fréchet derivative `innerSL ℝ (g x)`. -/
theorem hasFDerivAt (h : HasHolderCurvatureOn ν M f g X) {x : E} (hx : x ∈ X) :
    HasFDerivAt f (innerSL ℝ (g x)) x := h.2.2.2.1 x hx

/-- Fractional `(1 + ν)`-power Taylor upper bound for all `x, y ∈ X`. -/
theorem apply_le (h : HasHolderCurvatureOn ν M f g X) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + (M / (1 + ν)) * ‖x - y‖ ^ (1 + ν) :=
  h.2.2.2.2 x hx y hy

/-- Monotonicity of `HasHolderCurvatureOn` in the curvature constant `M ≤ M'`. -/
theorem mono_const (h : HasHolderCurvatureOn ν M f g X) (hMM' : M ≤ M') :
    HasHolderCurvatureOn ν M' f g X := by
  refine ⟨h.nu_nonneg, h.nu_le_one, h.nonneg.trans hMM', fun x hx ↦ h.hasFDerivAt hx,
    fun x hx y hy ↦ (h.apply_le hx hy).trans ?_⟩
  have hdiv : M / (1 + ν) ≤ M' / (1 + ν) :=
    div_le_div_of_nonneg_right hMM' h.one_add_nu_pos.le
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg (norm_nonneg (x - y)) _)) _

/-- Restriction of `HasHolderCurvatureOn` to any subset `X' ⊆ X`. -/
theorem subset (h : HasHolderCurvatureOn ν M f g X) (hX : X' ⊆ X) :
    HasHolderCurvatureOn ν M f g X' :=
  ⟨h.nu_nonneg, h.nu_le_one, h.nonneg, fun _ hx ↦ h.hasFDerivAt (hX hx),
    fun _ hx _ hy ↦ h.apply_le (hX hx) (hX hy)⟩

/-- Sum of two `(ν, Mᵢ)`-Hölder curvature pairs on `X` with the same exponent `ν`. -/
theorem add (h₁ : HasHolderCurvatureOn ν M₁ f₁ g₁ X) (h₂ : HasHolderCurvatureOn ν M₂ f₂ g₂ X) :
    HasHolderCurvatureOn ν (M₁ + M₂) (f₁ + f₂) (g₁ + g₂) X := by
  refine ⟨h₁.nu_nonneg, h₁.nu_le_one, add_nonneg h₁.nonneg h₂.nonneg, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.add_apply, map_add] using (h₁.hasFDerivAt hx).add (h₂.hasFDerivAt hx)
  · simp only [Pi.add_apply, inner_add_left]
    have u₁ := h₁.apply_le hx hy
    have u₂ := h₂.apply_le hx hy
    have hsplit : (M₁ + M₂) / (1 + ν) * ‖x - y‖ ^ (1 + ν) =
        (M₁ / (1 + ν)) * ‖x - y‖ ^ (1 + ν) + (M₂ / (1 + ν)) * ‖x - y‖ ^ (1 + ν) := by ring
    linarith

/-- Nonnegative scalar multiple of a `(ν, M)`-Hölder curvature pair on `X`. -/
theorem const_smul (h : HasHolderCurvatureOn ν M f g X) (hc : 0 ≤ c) :
    HasHolderCurvatureOn ν (c * M) (c • f) (c • g) X := by
  refine ⟨h.nu_nonneg, h.nu_le_one, mul_nonneg hc h.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.smul_apply, map_smul] using (h.hasFDerivAt hx).const_smul c
  · simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
    have hmul := mul_le_mul_of_nonneg_left (h.apply_le hx hy) hc
    have hring : c * (f x + ⟪g x, y - x⟫_ℝ + M / (1 + ν) * ‖x - y‖ ^ (1 + ν)) =
        c * f x + c * ⟪g x, y - x⟫_ℝ + c * M / (1 + ν) * ‖x - y‖ ^ (1 + ν) := by ring
    linarith

/-- Global `M`-Lipschitz gradient smoothness (`TauCeti.HasLipschitzGrad M f g`) implies
`(1, M)`-Hölder curvature on every subset `X : Set E`. -/
theorem of_hasLipschitzGrad (h : TauCeti.HasLipschitzGrad M f g) :
    HasHolderCurvatureOn 1 M f g X := by
  refine ⟨zero_le_one, le_rfl, h.nonneg, fun x _ ↦ h.hasFDerivAt x, fun x _ y _ ↦ ?_⟩
  have hdesc := h.apply_le_add_inner_add_div_norm_sq x y
  have hrpow : (M / (1 + (1 : ℝ))) * ‖x - y‖ ^ (1 + (1 : ℝ)) = M / 2 * ‖y - x‖ ^ 2 := by
    rw [norm_sub_rev x y, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  linarith

end HasHolderCurvatureOn

end HolderCurvature

/-! ### `(ν, M)`-Hölder gradient continuity and segment-integration bridge -/

section HolderGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Domain-restricted `(ν, M)`-Hölder gradient continuity on `X : Set E`: `0 ≤ ν ≤ 1`, `0 ≤ M`,
`f` has Fréchet derivative `innerSL ℝ (g x)` at every `x ∈ X`, and `‖g y - g x‖ ≤ M * ‖y - x‖ ^ ν`
for all `x, y ∈ X`. -/
def HasHolderGradOn (ν M : ℝ) (f : E → ℝ) (g : E → E) (X : Set E) : Prop :=
  0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x ∈ X, ∀ y ∈ X, ‖g y - g x‖ ≤ M * ‖y - x‖ ^ ν

/-- Definitional unfolding of `Optimization.HasHolderGradOn`. -/
theorem hasHolderGradOn_def (ν M : ℝ) (f : E → ℝ) (g : E → E) (X : Set E) :
    HasHolderGradOn ν M f g X =
      (0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, ‖g y - g x‖ ≤ M * ‖y - x‖ ^ ν) := rfl

@[simp, grind =]
theorem hasHolderGradOn_iff {ν M : ℝ} {f : E → ℝ} {g : E → E} {X : Set E} :
    HasHolderGradOn ν M f g X ↔
      0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, ‖g y - g x‖ ≤ M * ‖y - x‖ ^ ν :=
  Iff.rfl

namespace HasHolderGradOn

variable {ν M M' M₁ M₂ : ℝ} {f f₁ f₂ : E → ℝ} {g g₁ g₂ : E → E} {X X' : Set E}

/-- The Hölder exponent `ν` is nonnegative. -/
theorem nu_nonneg (h : HasHolderGradOn ν M f g X) : 0 ≤ ν := h.1

/-- The Hölder exponent `ν` is at most `1`. -/
theorem nu_le_one (h : HasHolderGradOn ν M f g X) : ν ≤ 1 := h.2.1

/-- The Hölder constant `M` is nonnegative. -/
theorem nonneg (h : HasHolderGradOn ν M f g X) : 0 ≤ M := h.2.2.1

/-- At every `x ∈ X`, `f` has Fréchet derivative `innerSL ℝ (g x)`. -/
theorem hasFDerivAt (h : HasHolderGradOn ν M f g X) {x : E} (hx : x ∈ X) :
    HasFDerivAt f (innerSL ℝ (g x)) x := h.2.2.2.1 x hx

/-- `(ν, M)`-Hölder bound `‖g y - g x‖ ≤ M * ‖y - x‖ ^ ν` for all `x, y ∈ X`. -/
theorem norm_sub_le (h : HasHolderGradOn ν M f g X) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    ‖g y - g x‖ ≤ M * ‖y - x‖ ^ ν :=
  h.2.2.2.2 x hx y hy

/-- Monotonicity of `HasHolderGradOn` in the Hölder constant `M ≤ M'`. -/
theorem mono_const (h : HasHolderGradOn ν M f g X) (hMM' : M ≤ M') :
    HasHolderGradOn ν M' f g X :=
  ⟨h.nu_nonneg, h.nu_le_one, h.nonneg.trans hMM', fun _ hx ↦ h.hasFDerivAt hx, fun _ hx _ hy ↦
    (h.norm_sub_le hx hy).trans
      (mul_le_mul_of_nonneg_right hMM' (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Restriction of `HasHolderGradOn` to any subset `X' ⊆ X`. -/
theorem subset (h : HasHolderGradOn ν M f g X) (hX : X' ⊆ X) :
    HasHolderGradOn ν M f g X' :=
  ⟨h.nu_nonneg, h.nu_le_one, h.nonneg, fun _ hx ↦ h.hasFDerivAt (hX hx),
    fun _ hx _ hy ↦ h.norm_sub_le (hX hx) (hX hy)⟩

/-- Negating a `(ν, M)`-Hölder gradient pair preserves `HasHolderGradOn`. -/
theorem neg (h : HasHolderGradOn ν M f g X) :
    HasHolderGradOn ν M (-f) (-g) X := by
  refine ⟨h.nu_nonneg, h.nu_le_one, h.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.neg_apply, map_neg] using (h.hasFDerivAt hx).neg
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact h.norm_sub_le hx hy

/-- Sum of two `(ν, Mᵢ)`-Hölder gradient pairs on `X` with the same exponent `ν`. -/
theorem add (h₁ : HasHolderGradOn ν M₁ f₁ g₁ X) (h₂ : HasHolderGradOn ν M₂ f₂ g₂ X) :
    HasHolderGradOn ν (M₁ + M₂) (f₁ + f₂) (g₁ + g₂) X := by
  refine ⟨h₁.nu_nonneg, h₁.nu_le_one, add_nonneg h₁.nonneg h₂.nonneg, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.add_apply, map_add] using (h₁.hasFDerivAt hx).add (h₂.hasFDerivAt hx)
  · simp only [Pi.add_apply]
    calc
      ‖g₁ y + g₂ y - (g₁ x + g₂ x)‖ = ‖(g₁ y - g₁ x) + (g₂ y - g₂ x)‖ := by congr 1; abel
      _ ≤ ‖g₁ y - g₁ x‖ + ‖g₂ y - g₂ x‖ := norm_add_le _ _
      _ ≤ M₁ * ‖y - x‖ ^ ν + M₂ * ‖y - x‖ ^ ν :=
        add_le_add (h₁.norm_sub_le hx hy) (h₂.norm_sub_le hx hy)
      _ = (M₁ + M₂) * ‖y - x‖ ^ ν := by ring

/-- Scalar multiple of a `(ν, M)`-Hölder gradient pair on `X` by any `c : ℝ`. -/
theorem const_smul (h : HasHolderGradOn ν M f g X) (c : ℝ) :
    HasHolderGradOn ν (|c| * M) (c • f) (c • g) X := by
  refine ⟨h.nu_nonneg, h.nu_le_one, mul_nonneg (abs_nonneg c) h.nonneg, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.smul_apply, map_smul] using (h.hasFDerivAt hx).const_smul c
  · rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_sub_le hx hy) (abs_nonneg c)

/-- When `0 < ν`, any `(ν, M)`-Hölder gradient field `g` on `X` is continuous on `X`. -/
theorem continuousOn_grad (h : HasHolderGradOn ν M f g X) (hν : 0 < ν) :
    ContinuousOn g X := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  rcases h.nonneg.eq_or_lt with hM0 | hMpos
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    have h0 := h.norm_sub_le hx hy
    rw [← hM0, zero_mul, norm_le_zero_iff] at h0; simpa [dist_eq_norm, h0] using hε
  · refine ⟨(ε / M) ^ (1 / ν), Real.rpow_pos_of_pos (div_pos hε hMpos) _, fun y hy hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have hpow : ‖y - x‖ ^ ν < ε / M :=
      (Real.rpow_lt_rpow (norm_nonneg _) hdist hν).trans_eq <| by
        rw [← Real.rpow_mul (div_nonneg hε.le hMpos.le), one_div_mul_cancel hν.ne', Real.rpow_one]
    exact (h.norm_sub_le hx hy).trans_lt
      ((mul_lt_mul_of_pos_left hpow hMpos).trans_eq (mul_div_cancel₀ ε hMpos.ne'))

/-- Global `M`-Lipschitz gradient smoothness (`TauCeti.HasLipschitzGrad M f g`) implies
`(1, M)`-Hölder gradient continuity on every subset `X : Set E`. -/
theorem of_hasLipschitzGrad (h : TauCeti.HasLipschitzGrad M f g) :
    HasHolderGradOn 1 M f g X :=
  ⟨zero_le_one, le_rfl, h.nonneg, fun x _ ↦ h.hasFDerivAt x,
    fun x _ y _ ↦ by simpa only [Real.rpow_one] using h.lipschitz y x⟩

private lemma hasDerivAt_segment_sub (h : HasHolderGradOn ν M f g X) (hX : Convex ℝ X)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)) - s * ⟪g x, y - x⟫_ℝ)
      ⟪g (x + t • (y - x)) - g x, y - x⟫_ℝ t := by
  have hmem : x + t • (y - x) ∈ X := hX.add_smul_sub_mem hx hy ht
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
      ⟪g (x + t • (y - x)), y - x⟫_ℝ t := by
    simpa [Function.comp_def] using (h.hasFDerivAt hmem).comp_hasDerivAt t hline
  have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, y - x⟫_ℝ) ⟪g x, y - x⟫_ℝ t := by
    simpa using (hasDerivAt_id t).mul_const ⟪g x, y - x⟫_ℝ
  simpa [inner_sub_left] using hcomp.fun_sub hlin

private lemma abs_inner_grad_segment_le (h : HasHolderGradOn ν M f g X) (hX : Convex ℝ X)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |⟪g (x + t • (y - x)) - g x, y - x⟫_ℝ| ≤ M * ‖x - y‖ ^ (1 + ν) * t ^ ν := by
  have hmem : x + t • (y - x) ∈ X := hX.add_smul_sub_mem hx hy ht
  have hcs := abs_real_inner_le_norm (g (x + t • (y - x)) - g x) (y - x)
  have hhg := h.norm_sub_le hx hmem
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
    Real.mul_rpow ht.1 (norm_nonneg (y - x))] at hhg
  have hprod : M * (t ^ ν * ‖y - x‖ ^ ν) * ‖y - x‖ = M * ‖x - y‖ ^ (1 + ν) * t ^ ν := by
    rw [norm_sub_rev y x]
    rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith [h.nu_nonneg]), mul_zero, zero_mul]
    · rw [Real.rpow_add hpos 1 ν, Real.rpow_one]; ring
  exact hcs.trans ((mul_le_mul_of_nonneg_right hhg (norm_nonneg _)).trans_eq hprod)

/-- On a convex set `X`, the directional gradient increment
`t ↦ ⟪g (x + t • (y - x)) - g x, y - x⟫_ℝ` is Lebesgue interval-integrable on `[0, 1]` for all
`x, y ∈ X` and every `ν ∈ [0, 1]` (including `ν = 0`). -/
theorem intervalIntegrable_inner_grad_sub (h : HasHolderGradOn ν M f g X) (hX : Convex ℝ X)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    IntervalIntegrable (fun t : ℝ ↦ ⟪g (x + t • (y - x)) - g x, y - x⟫_ℝ) volume 0 1 := by
  let ψ : ℝ → ℝ := fun s ↦ f (x + s • (y - x)) - s * ⟪g x, y - x⟫_ℝ
  let ψ' : ℝ → ℝ := fun s ↦ ⟪g (x + s • (y - x)) - g x, y - x⟫_ℝ
  have hBi : IntervalIntegrable (fun s : ℝ ↦ M * ‖x - y‖ ^ (1 + ν) * s ^ ν) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [h.nu_nonneg])).const_mul _
  have hae_eq : deriv ψ =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] ψ' := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact (h.hasDerivAt_segment_sub hX hx hy (Ioc_subset_Icc_self ht)).deriv
  refine hBi.mono_fun ((aestronglyMeasurable_deriv ψ _).congr hae_eq) ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [uIoc_of_le zero_le_one] at ht
  exact (Real.norm_eq_abs _ ▸ h.abs_inner_grad_segment_le hX hx hy
    (Ioc_subset_Icc_self ht)).trans (le_abs_self _)

/-- Exact segment-integration identity on a convex set `X`:
`∫ t in (0 : ℝ)..1, ⟪g (x + t • (y - x)) - g x, y - x⟫_ℝ = f y - f x - ⟪g x, y - x⟫_ℝ`. -/
theorem integral_inner_grad_sub (h : HasHolderGradOn ν M f g X) (hX : Convex ℝ X)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    (∫ t in (0 : ℝ)..1, ⟪g (x + t • (y - x)) - g x, y - x⟫_ℝ) = f y - f x - ⟪g x, y - x⟫_ℝ := by
  let ψ : ℝ → ℝ := fun s ↦ f (x + s • (y - x)) - s * ⟪g x, y - x⟫_ℝ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ψ)
    (f' := fun t : ℝ ↦ ⟪g (x + t • (y - x)) - g x, y - x⟫_ℝ)
    (fun t ht ↦ h.hasDerivAt_segment_sub hX hx hy (by rwa [uIcc_of_le zero_le_one] at ht))
    (h.intervalIntegrable_inner_grad_sub hX hx hy)
  have h1 : ψ 1 - ψ 0 = f y - f x - ⟪g x, y - x⟫_ℝ := by
    simp only [ψ, one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  exact hftc.trans h1

/-- **Segment-integration bridge:** on a convex set `X`, `(ν, M)`-Hölder continuous gradients
imply `(ν, M)`-Hölder curvature (`HasHolderCurvatureOn ν M f g X`). -/
theorem hasHolderCurvatureOn (h : HasHolderGradOn ν M f g X) (hX : Convex ℝ X) :
    HasHolderCurvatureOn ν M f g X := by
  refine ⟨h.nu_nonneg, h.nu_le_one, h.nonneg, fun x hx ↦ h.hasFDerivAt hx, fun x hx y hy ↦ ?_⟩
  have hint := h.intervalIntegrable_inner_grad_sub hX hx hy
  have hBint : IntervalIntegrable (fun t : ℝ ↦ M * ‖x - y‖ ^ (1 + ν) * t ^ ν) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [h.nu_nonneg])).const_mul _
  have hmono : (∫ t in (0 : ℝ)..1, ⟪g (x + t • (y - x)) - g x, y - x⟫_ℝ) ≤
      ∫ t in (0 : ℝ)..1, M * ‖x - y‖ ^ (1 + ν) * t ^ ν :=
    intervalIntegral.integral_mono_on zero_le_one hint hBint fun t ht ↦
      (le_abs_self _).trans (h.abs_inner_grad_segment_le hX hx hy ht)
  rw [h.integral_inner_grad_sub hX hx hy, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [h.nu_nonneg])), Real.one_rpow,
    Real.zero_rpow (by linarith [h.nu_nonneg])] at hmono
  have hrhs : M * ‖x - y‖ ^ (1 + ν) * ((1 - 0) / (ν + 1)) =
      (M / (1 + ν)) * ‖x - y‖ ^ (1 + ν) := by ring
  linarith

/-- Two-sided `(ν, M)`-Hölder Taylor sandwich on a convex set `X`:
`|f y - f x - ⟪g x, y - x⟫_ℝ| ≤ (M / (1 + ν)) * ‖x - y‖ ^ (1 + ν)`. -/
theorem abs_sub_sub_inner_le (h : HasHolderGradOn ν M f g X) (hX : Convex ℝ X)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    |f y - f x - ⟪g x, y - x⟫_ℝ| ≤ (M / (1 + ν)) * ‖x - y‖ ^ (1 + ν) := by
  refine abs_le.2 ⟨?_, by linarith [(h.hasHolderCurvatureOn hX).apply_le hx hy]⟩
  have hneg := (h.neg.hasHolderCurvatureOn hX).apply_le hx hy
  simp only [Pi.neg_apply, inner_neg_left] at hneg
  linarith

end HasHolderGradOn

end HolderGrad

/-! ### Nesterov inexact quadratic oracle scale and upper bound -/

section HolderQuadraticScale

/-- Nesterov's inexact quadratic oracle scale
`((1 - ν) / ((1 + ν) * τ)) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν))` converting `(ν, M)`-Hölder
curvature into a quadratic upper bound with additive tolerance `τ / 2`. At `ν = 1`,
`0 ^ (0 : ℝ) = 1` yields `holderQuadraticScale 1 M τ = M`. -/
def holderQuadraticScale (ν M τ : ℝ) : ℝ :=
  ((1 - ν) / ((1 + ν) * τ)) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν))

/-- Definitional unfolding of `Optimization.holderQuadraticScale`. -/
theorem holderQuadraticScale_def (ν M τ : ℝ) :
    holderQuadraticScale ν M τ =
      ((1 - ν) / ((1 + ν) * τ)) ^ ((1 - ν) / (1 + ν)) * M ^ (2 / (1 + ν)) := rfl

/-- At `ν = 1`, `holderQuadraticScale 1 M τ` simplifies unconditionally to `M`. -/
@[simp, grind =]
theorem holderQuadraticScale_one (M τ : ℝ) : holderQuadraticScale 1 M τ = M := by
  rw [holderQuadraticScale_def]
  norm_num

/-- At `M = 0` and `0 ≤ ν`, `holderQuadraticScale ν 0 τ = 0`. -/
theorem holderQuadraticScale_zero_const {ν : ℝ} (hν : 0 ≤ ν) (τ : ℝ) :
    holderQuadraticScale ν 0 τ = 0 := by
  have hpos : (2 : ℝ) / (1 + ν) ≠ 0 := div_ne_zero two_ne_zero (by linarith)
  rw [holderQuadraticScale_def, Real.zero_rpow hpos, mul_zero]

/-- Nonnegativity of `holderQuadraticScale ν M τ` for `0 ≤ ν ≤ 1`, `0 ≤ M`, and `0 < τ`. -/
theorem holderQuadraticScale_nonneg {ν M τ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hM : 0 ≤ M)
    (hτ : 0 < τ) : 0 ≤ holderQuadraticScale ν M τ := by
  rw [holderQuadraticScale_def]
  have hbase : 0 ≤ (1 - ν) / ((1 + ν) * τ) :=
    div_nonneg (sub_nonneg.2 hν₁) (mul_pos (by linarith) hτ).le
  exact mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hM _)

/-- Strict positivity of `holderQuadraticScale ν M τ` for `0 ≤ ν ≤ 1`, `0 < M`, and `0 < τ`. -/
theorem holderQuadraticScale_pos {ν M τ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hM : 0 < M)
    (hτ : 0 < τ) : 0 < holderQuadraticScale ν M τ := by
  rcases eq_or_lt_of_le hν₁ with rfl | hνlt
  · simpa using hM
  · rw [holderQuadraticScale_def]
    have hbase : 0 < (1 - ν) / ((1 + ν) * τ) :=
      div_pos (sub_pos.2 hνlt) (mul_pos (by linarith) hτ)
    exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos hM _)

/-- Monotonicity of `holderQuadraticScale ν M τ` in `M ≥ 0` for `0 ≤ ν ≤ 1` and `0 < τ`. -/
theorem holderQuadraticScale_mono_const {ν M₁ M₂ τ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hτ : 0 < τ)
    (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    holderQuadraticScale ν M₁ τ ≤ holderQuadraticScale ν M₂ τ := by
  rw [holderQuadraticScale_def, holderQuadraticScale_def]
  have hbase : 0 ≤ (1 - ν) / ((1 + ν) * τ) :=
    div_nonneg (sub_nonneg.2 hν₁) (mul_pos (by linarith) hτ).le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hM₁ hM (div_nonneg zero_le_two (by linarith)))
    (Real.rpow_nonneg hbase _)

/-- Antitonicity of `holderQuadraticScale ν M τ` in the tolerance `τ > 0` for `0 ≤ ν ≤ 1` and
`0 ≤ M`. -/
theorem holderQuadraticScale_antitone_tau {ν M τ₁ τ₂ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hM : 0 ≤ M) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    holderQuadraticScale ν M τ₂ ≤ holderQuadraticScale ν M τ₁ := by
  rw [holderQuadraticScale_def, holderQuadraticScale_def]
  have h1nu : 0 < 1 + ν := by linarith
  have hden₁ : 0 < (1 + ν) * τ₁ := mul_pos h1nu hτ₁
  have hden₂ : 0 < (1 + ν) * τ₂ := mul_pos h1nu (hτ₁.trans_le hτ)
  have hdiv : (1 - ν) / ((1 + ν) * τ₂) ≤ (1 - ν) / ((1 + ν) * τ₁) :=
    div_le_div_of_nonneg_left (sub_nonneg.2 hν₁) hden₁ (mul_le_mul_of_nonneg_left hτ h1nu.le)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (div_nonneg (sub_nonneg.2 hν₁) hden₂.le) hdiv
      (div_nonneg (sub_nonneg.2 hν₁) h1nu.le))
    (Real.rpow_nonneg hM _)

end HolderQuadraticScale

/-! ### Young's inequality coupling estimate for weakly smooth sliding -/

section YoungSliding

private lemma holderConjugate_two_div {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) :
    Real.HolderConjugate (2 / (1 + ν)) (2 / (1 - ν)) :=
  ⟨by rw [inv_div, inv_div, inv_one]; ring,
    div_pos zero_lt_two (by linarith), div_pos zero_lt_two (by linarith)⟩

private lemma young_sliding_decomp {ν M β γ r : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hM : 0 ≤ M)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hr : 0 ≤ r) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a * b = (M * γ ^ (1 + ν) / (1 + ν)) * r ^ (1 + ν) ∧
      a ^ (2 / (1 + ν)) / (2 / (1 + ν)) = (β * γ / 2) * r ^ 2 ∧
      b ^ (2 / (1 - ν)) / (2 / (1 - ν)) =
        ((1 - ν) / (2 * (1 + ν))) * M ^ (2 / (1 - ν)) * (γ / β) ^ ((1 + ν) / (1 - ν)) := by
  have h1p : 0 < 1 + ν := by linarith
  have h1m : 0 < 1 - ν := by linarith
  set p : ℝ := 2 / (1 + ν); set q : ℝ := 2 / (1 - ν)
  set a : ℝ := (1 + ν) ^ (-(1 + ν) / 2) * ((β * γ) ^ ((1 + ν) / 2) * r ^ (1 + ν))
  set b : ℝ := (1 + ν) ^ (-(1 - ν) / 2) * (M * (γ / β) ^ ((1 + ν) / 2))
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg h1p.le _)
    (mul_nonneg (Real.rpow_nonneg (mul_nonneg hβ.le hγ) _) (Real.rpow_nonneg hr _))
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg h1p.le _)
    (mul_nonneg hM (Real.rpow_nonneg (div_nonneg hγ hβ.le) _))
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · have hnu_prod : (1 + ν) ^ (-(1 + ν) / 2) * (1 + ν) ^ (-(1 - ν) / 2) = (1 + ν)⁻¹ := by
      rw [← Real.rpow_add h1p, show -(1 + ν) / 2 + -(1 - ν) / 2 = -1 by ring, Real.rpow_neg_one]
    have hγ_prod : (β * γ) ^ ((1 + ν) / 2) * (γ / β) ^ ((1 + ν) / 2) = γ ^ (1 + ν) := by
      rw [← Real.mul_rpow (mul_nonneg hβ.le hγ) (div_nonneg hγ hβ.le),
        show β * γ * (γ / β) = γ ^ (2 : ℝ) by rw [Real.rpow_two]; field_simp [hβ.ne'],
        ← Real.rpow_mul hγ, show 2 * ((1 + ν) / 2) = 1 + ν by ring]
    calc
      a * b = M * ((1 + ν) ^ (-(1 + ν) / 2) * (1 + ν) ^ (-(1 - ν) / 2)) *
          ((β * γ) ^ ((1 + ν) / 2) * (γ / β) ^ ((1 + ν) / 2)) * r ^ (1 + ν) := by
            dsimp only [a, b]; ring
      _ = M * (1 + ν)⁻¹ * γ ^ (1 + ν) * r ^ (1 + ν) := by rw [hnu_prod, hγ_prod]
      _ = (M * γ ^ (1 + ν) / (1 + ν)) * r ^ (1 + ν) := by ring
  · have h₁ : ((1 + ν) ^ (-(1 + ν) / 2)) ^ p = (1 + ν)⁻¹ := by
      dsimp only [p]; rw [← Real.rpow_mul h1p.le, show -(1 + ν) / 2 * (2 / (1 + ν)) = -1 by
        field_simp [h1p.ne'], Real.rpow_neg_one]
    have h₂ : ((β * γ) ^ ((1 + ν) / 2)) ^ p = β * γ := by
      dsimp only [p]; rw [← Real.rpow_mul (mul_nonneg hβ.le hγ),
        show (1 + ν) / 2 * (2 / (1 + ν)) = 1 by field_simp [h1p.ne'], Real.rpow_one]
    have h₃ : (r ^ (1 + ν)) ^ p = r ^ 2 := by
      dsimp only [p]; rw [← Real.rpow_mul hr, mul_div_cancel₀ _ h1p.ne', Real.rpow_two]
    have hap0 : a ^ p = (1 + ν)⁻¹ * (β * γ * r ^ 2) := by
      dsimp only [a]
      rw [Real.mul_rpow (Real.rpow_nonneg h1p.le _)
        (mul_nonneg (Real.rpow_nonneg (mul_nonneg hβ.le hγ) _) (Real.rpow_nonneg hr _)),
        Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hβ.le hγ) _) (Real.rpow_nonneg hr _),
        h₁, h₂, h₃]
    rw [hap0]; dsimp only [p]; field_simp [h1p.ne']
  · have h₁ : ((1 + ν) ^ (-(1 - ν) / 2)) ^ q = (1 + ν)⁻¹ := by
      dsimp only [q]; rw [← Real.rpow_mul h1p.le, show -(1 - ν) / 2 * (2 / (1 - ν)) = -1 by
        field_simp [h1m.ne'], Real.rpow_neg_one]
    have h₂ : ((γ / β) ^ ((1 + ν) / 2)) ^ q = (γ / β) ^ ((1 + ν) / (1 - ν)) := by
      dsimp only [q]; rw [← Real.rpow_mul (div_nonneg hγ hβ.le)]; congr 1; field_simp [h1m.ne']
    have hbq0 : b ^ q = (1 + ν)⁻¹ * (M ^ (2 / (1 - ν)) * (γ / β) ^ ((1 + ν) / (1 - ν))) := by
      dsimp only [b]
      rw [Real.mul_rpow (Real.rpow_nonneg h1p.le _)
        (mul_nonneg hM (Real.rpow_nonneg (div_nonneg hγ hβ.le) _)),
        Real.mul_rpow hM (Real.rpow_nonneg (div_nonneg hγ hβ.le) _), h₁, h₂]
    rw [hbq0]; dsimp only [q]; field_simp [h1p.ne', h1m.ne']

/-- **Young coupling estimate for weakly smooth sliding:** for `0 ≤ ν < 1`, `0 ≤ M`, `0 < β`,
`0 ≤ γ`, and `0 ≤ r`,
`-(β * γ / 2) * r ^ 2 + (M * γ ^ (1 + ν) / (1 + ν)) * r ^ (1 + ν) ≤
  ((1 - ν) / (2 * (1 + ν))) * M ^ (2 / (1 - ν)) * (γ / β) ^ ((1 + ν) / (1 - ν))`. -/
theorem young_holder_sub_le {ν M β γ r : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hM : 0 ≤ M)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hr : 0 ≤ r) :
    -(β * γ / 2) * r ^ 2 + (M * γ ^ (1 + ν) / (1 + ν)) * r ^ (1 + ν) ≤
      ((1 - ν) / (2 * (1 + ν))) * M ^ (2 / (1 - ν)) * (γ / β) ^ ((1 + ν) / (1 - ν)) := by
  obtain ⟨a, b, ha, hb, hab, hap, hbq⟩ := young_sliding_decomp hν₀ hν₁ hM hβ hγ hr
  have hyoung := Real.young_inequality_of_nonneg ha hb (holderConjugate_two_div hν₀ hν₁)
  linarith

/-- Sharpness of `young_holder_sub_le`: for all `0 ≤ ν < 1`, `0 ≤ M`, `0 < β`, and `0 ≤ γ`,
equality is attained in `young_holder_sub_le` at an explicit radius `r ≥ 0`. -/
theorem exists_young_holder_sub_eq {ν M β γ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hM : 0 ≤ M)
    (hβ : 0 < β) (hγ : 0 ≤ γ) :
    ∃ r : ℝ, 0 ≤ r ∧
      -(β * γ / 2) * r ^ 2 + (M * γ ^ (1 + ν) / (1 + ν)) * r ^ (1 + ν) =
        ((1 - ν) / (2 * (1 + ν))) * M ^ (2 / (1 - ν)) * (γ / β) ^ ((1 + ν) / (1 - ν)) := by
  have h1p : 0 < 1 + ν := by linarith
  have h1m : 0 < 1 - ν := by linarith
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · refine ⟨0, le_rfl, ?_⟩
    rw [zero_div, Real.zero_rpow h1p.ne', Real.zero_rpow (div_pos h1p h1m).ne']; ring
  · have hrad : 0 ≤ (M ^ (2 / (1 - ν)) * (γ / β) ^ ((1 + ν) / (1 - ν))) / (β * γ) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hM _)
        (Real.rpow_nonneg (div_pos hγ_pos hβ).le _)) (mul_pos hβ hγ_pos).le
    set r : ℝ := Real.sqrt ((M ^ (2 / (1 - ν)) * (γ / β) ^ ((1 + ν) / (1 - ν))) / (β * γ))
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    obtain ⟨a, b, ha, hb, hab, hap, hbq⟩ := young_sliding_decomp hν₀ hν₁ hM hβ hγ_pos.le hr
    refine ⟨r, hr, ?_⟩
    have hp_pos : (0 : ℝ) < 2 / (1 + ν) := div_pos zero_lt_two h1p
    have hq_pos : (0 : ℝ) < 2 / (1 - ν) := div_pos zero_lt_two h1m
    have hap_eq : a ^ (2 / (1 + ν)) = b ^ (2 / (1 - ν)) := by
      have ha_val := (div_eq_iff hp_pos.ne').1 hap
      have hb_val := (div_eq_iff hq_pos.ne').1 hbq
      rw [Real.sq_sqrt hrad] at ha_val
      have hbg_ne : β * γ ≠ 0 := (mul_pos hβ hγ_pos).ne'
      rw [ha_val, hb_val]; field_simp [h1p.ne', h1m.ne', hbg_ne]
    have heq := (Real.young_inequality_eq_iff_of_nonneg ha hb
      (holderConjugate_two_div hν₀ hν₁)).2 hap_eq
    linarith

private lemma young_rhs_holderQuadraticScale {ν M τ : ℝ} (hν₀ : 0 ≤ ν) (hνlt : ν < 1)
    (hM : 0 < M) (hτ : 0 < τ) :
    ((1 - ν) / (2 * (1 + ν))) * M ^ (2 / (1 - ν)) *
      (1 / holderQuadraticScale ν M τ) ^ ((1 + ν) / (1 - ν)) = τ / 2 := by
  have h1p : 0 < 1 + ν := by linarith
  have h1m : 0 < 1 - ν := by linarith
  have hbase : 0 < (1 - ν) / ((1 + ν) * τ) := div_pos h1m (mul_pos h1p hτ)
  have hpow : (holderQuadraticScale ν M τ) ^ ((1 + ν) / (1 - ν)) =
      ((1 - ν) / ((1 + ν) * τ)) * M ^ (2 / (1 - ν)) := by
    rw [holderQuadraticScale_def,
      Real.mul_rpow (Real.rpow_nonneg hbase.le _) (Real.rpow_nonneg hM.le _),
      ← Real.rpow_mul hbase.le, ← Real.rpow_mul hM.le,
      show (1 - ν) / (1 + ν) * ((1 + ν) / (1 - ν)) = 1 by field_simp [h1p.ne', h1m.ne'],
      show 2 / (1 + ν) * ((1 + ν) / (1 - ν)) = 2 / (1 - ν) by field_simp [h1p.ne', h1m.ne'],
      Real.rpow_one]
  have hMpow_ne : M ^ (2 / (1 - ν)) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  rw [one_div, Real.inv_rpow (holderQuadraticScale_pos hν₀ hνlt.le hM hτ).le, hpow]
  field_simp [h1p.ne', h1m.ne', hτ.ne', hMpow_ne]

private lemma holder_rpow_le_quadratic_add_half {ν M τ r : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hM : 0 ≤ M) (hτ : 0 < τ) (hr : 0 ≤ r) :
    (M / (1 + ν)) * r ^ (1 + ν) ≤ (holderQuadraticScale ν M τ / 2) * r ^ 2 + τ / 2 := by
  by_cases hν : ν = 1
  · subst hν
    rw [holderQuadraticScale_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]; linarith
  · rcases hM.eq_or_lt with rfl | hM_pos
    · rw [holderQuadraticScale_zero_const hν₀]; simp; linarith
    · have hνlt := lt_of_le_of_ne hν₁ hν
      have hy := young_holder_sub_le hν₀ hνlt hM_pos.le
        (holderQuadraticScale_pos hν₀ hν₁ hM_pos hτ) zero_le_one hr
      rw [mul_one, Real.one_rpow, mul_one, young_rhs_holderQuadraticScale hν₀ hνlt hM_pos hτ] at hy
      linarith

private lemma exists_holder_rpow_eq_quadratic_add_half {ν M τ : ℝ} (hν₀ : 0 ≤ ν) (hνlt : ν < 1)
    (hM : 0 < M) (hτ : 0 < τ) :
    ∃ r : ℝ, 0 < r ∧
      (M / (1 + ν)) * r ^ (1 + ν) = (holderQuadraticScale ν M τ / 2) * r ^ 2 + τ / 2 := by
  obtain ⟨r, hr, heq⟩ := exists_young_holder_sub_eq hν₀ hνlt hM.le
    (holderQuadraticScale_pos hν₀ hνlt.le hM hτ) zero_le_one
  rw [mul_one, Real.one_rpow, mul_one, young_rhs_holderQuadraticScale hν₀ hνlt hM hτ] at heq
  have hr_pos : 0 < r := hr.lt_of_ne' fun hr0 ↦ by
    subst hr0
    rw [Real.zero_rpow (by linarith : (1 : ℝ) + ν ≠ 0)] at heq
    linarith
  exact ⟨r, hr_pos, by linarith⟩

end YoungSliding

/-! ### Inexact quadratic upper bound on inner product spaces -/

section InexactQuadraticBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Nesterov inexact quadratic upper bound:** if `(f, g)` satisfies
`HasHolderCurvatureOn ν M f g X`, `0 < τ`, and `holderQuadraticScale ν M τ ≤ L`, then
`f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 + τ / 2` for all `x, y ∈ X`. -/
theorem HasHolderCurvatureOn.apply_le_add_inner_add_div_norm_sq {ν M τ L : ℝ} {f : E → ℝ}
    {g : E → E} {X : Set E} (h : HasHolderCurvatureOn ν M f g X) (hτ : 0 < τ)
    (hL : holderQuadraticScale ν M τ ≤ L) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 + τ / 2 := by
  have hcurv := h.apply_le hx hy
  rw [norm_sub_rev x y] at hcurv
  have hyoung := holder_rpow_le_quadratic_add_half h.nu_nonneg h.nu_le_one h.nonneg hτ
    (norm_nonneg (y - x))
  have hmono : (holderQuadraticScale ν M τ / 2) * ‖y - x‖ ^ 2 ≤ (L / 2) * ‖y - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- On a convex set `X`, `(ν, M)`-Hölder gradient continuity yields the inexact quadratic upper
bound `f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 + τ / 2` whenever `0 < τ` and
`holderQuadraticScale ν M τ ≤ L`. -/
theorem HasHolderGradOn.apply_le_add_inner_add_div_norm_sq {ν M τ L : ℝ} {f : E → ℝ}
    {g : E → E} {X : Set E} (h : HasHolderGradOn ν M f g X) (hX : Convex ℝ X) (hτ : 0 < τ)
    (hL : holderQuadraticScale ν M τ ≤ L) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 + τ / 2 :=
  (h.hasHolderCurvatureOn hX).apply_le_add_inner_add_div_norm_sq hτ hL hx hy

end InexactQuadraticBound

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive witness: `x ↦ (1 / 2) * ‖x‖ ^ 2` with gradient `id` satisfies
`HasHolderGradOn 1 1` on every subset `X : Set E`. -/
theorem hasHolderGradOn_half_norm_sq (X : Set E) :
    HasHolderGradOn 1 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id X := by
  have hfun : (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : E ↦ ‖x‖ ^ 2 / 2 :=
    funext fun x ↦ by ring
  rw [hfun]
  exact HasHolderGradOn.of_hasLipschitzGrad TauCeti.hasLipschitzGrad_half_norm_sq

/-- Positive witness: `x ↦ (1 / 2) * ‖x‖ ^ 2` with gradient `id` satisfies
`HasHolderCurvatureOn 1 1` on every subset `X : Set E`. -/
theorem hasHolderCurvatureOn_half_norm_sq (X : Set E) :
    HasHolderCurvatureOn 1 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id X := by
  have hfun : (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : E ↦ ‖x‖ ^ 2 / 2 :=
    funext fun x ↦ by ring
  rw [hfun]
  exact HasHolderCurvatureOn.of_hasLipschitzGrad TauCeti.hasLipschitzGrad_half_norm_sq

/-- Sharpness witness: on any nontrivial real inner product space `E`, `x ↦ (1 / 2) * ‖x‖ ^ 2`
with gradient `id` fails `HasHolderCurvatureOn 1 M` on `Set.univ` whenever `M < 1`. -/
theorem not_hasHolderCurvatureOn_half_norm_sq_of_lt [Nontrivial E] {M : ℝ} (hM : M < 1) :
    ¬ HasHolderCurvatureOn 1 M (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id Set.univ := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle := h.apply_le (mem_univ (0 : E)) (mem_univ v)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, id_eq,
    inner_zero_left, sub_zero, zero_add, zero_sub, norm_neg] at hle
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at hle
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  nlinarith

/-- Non-vacuity and constant-sharpness witness on any nontrivial real inner product space `E`:
there exists a pair `(f, g)` satisfying `HasHolderCurvatureOn 1 1 f g Set.univ` that fails
`HasHolderCurvatureOn 1 M f g Set.univ` for every `M < 1`. -/
theorem exists_not_hasHolderCurvatureOn_of_lt [Nontrivial E] {M : ℝ} (hM : M < 1) :
    ∃ (f : E → ℝ) (g : E → E),
      HasHolderCurvatureOn 1 1 f g Set.univ ∧ ¬ HasHolderCurvatureOn 1 M f g Set.univ :=
  ⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, id, hasHolderCurvatureOn_half_norm_sq Set.univ,
    not_hasHolderCurvatureOn_half_norm_sq_of_lt hM⟩

private lemma exists_unit_vec [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']

private lemma abs_rpow_sub_rpow_le {a b ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hν₀ : 0 ≤ ν)
    (hν₁ : ν ≤ 1) : |a ^ ν - b ^ ν| ≤ |a - b| ^ ν := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hba)
  have hsub : 0 ≤ a - b := sub_nonneg.2 hba
  have hle : a ^ ν ≤ b ^ ν + (a - b) ^ ν := by
    simpa only [add_sub_cancel] using Real.rpow_add_le_add_rpow hb hsub hν₀ hν₁
  rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb hba hν₀)), abs_of_nonneg hsub]
  linarith

private lemma abs_max_zero_sub_le (s t : ℝ) : |max 0 s - max 0 t| ≤ |s - t| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> cases le_total 0 s <;> cases le_total 0 t <;>
    simp only [max_eq_left, max_eq_right, *] <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]

private lemma hasDerivAt_max_zero_rpow {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ (1 + ν) / (1 + ν)) ((max 0 t) ^ ν) t := by
  have h1p : (1 : ℝ) ≤ 1 + ν := by linarith
  have h1p_ne : (1 : ℝ) + ν ≠ 0 := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ (1 + ν) / (1 + ν)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_left hs.le, Real.zero_rpow h1p_ne, zero_div]
    rw [max_eq_left ht.le, Real.zero_rpow hν.ne']
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hν.ne', ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    have hleft : HasDerivWithinAt (fun s : ℝ ↦ (max 0 s) ^ (1 + ν) / (1 + ν)) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun s hs ↦ by rw [max_eq_left hs, Real.zero_rpow h1p_ne, zero_div])
        (by rw [max_self, Real.zero_rpow h1p_ne, zero_div])
    have hright : HasDerivWithinAt (fun s : ℝ ↦ (max 0 s) ^ (1 + ν) / (1 + ν)) 0 (Ici 0) 0 := by
      have hd := ((Real.hasDerivAt_rpow_const (x := 0) (Or.inr h1p)).div_const
        (1 + ν)).hasDerivWithinAt (s := Ici 0)
      rw [add_sub_cancel_left, Real.zero_rpow hν.ne', mul_zero, zero_div] at hd
      exact hd.congr (fun s hs ↦ by rw [max_eq_right hs]) (by rw [max_self])
    exact hleft.union hright
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ (1 + ν) / (1 + ν)) =ᶠ[𝓝 t]
        fun s ↦ s ^ (1 + ν) / (1 + ν) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; rw [max_eq_right hs.le]
    have hd := (Real.hasDerivAt_rpow_const (x := t) (p := 1 + ν) (Or.inl ht.ne')).div_const
      (1 + ν)
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h1p_ne] at hd
    rw [max_eq_right ht.le]; exact hd.congr_of_eventuallyEq hev

/-- Fractional rectified-power witness: for every `0 < ν ≤ 1`, `0 ≤ M`, and unit vector `u : E`,
`f(x) = (M / (1 + ν)) * (max 0 ⟪u, x⟫_ℝ) ^ (1 + ν)` with gradient
`g(x) = (M * (max 0 ⟪u, x⟫_ℝ) ^ ν) • u` satisfies `HasHolderGradOn ν M f g Set.univ`. -/
theorem hasHolderGradOn_max_inner_rpow {ν M : ℝ} {u : E} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1)
    (hM : 0 ≤ M) (hu : ‖u‖ = 1) :
    HasHolderGradOn ν M (fun x ↦ (M / (1 + ν)) * (max 0 ⟪u, x⟫_ℝ) ^ (1 + ν))
      (fun x ↦ (M * (max 0 ⟪u, x⟫_ℝ) ^ ν) • u) Set.univ := by
  refine ⟨hν₀.le, hν₁, hM, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · have hcomp := ((hasDerivAt_max_zero_rpow hν₀ ⟪u, x⟫_ℝ).const_mul M).comp_hasFDerivAt x
      (innerSL ℝ u).hasFDerivAt
    have hfun : ((fun y : ℝ ↦ M * ((max 0 y) ^ (1 + ν) / (1 + ν))) ∘ inner ℝ u) =
        fun z : E ↦ (M / (1 + ν)) * (max 0 ⟪u, z⟫_ℝ) ^ (1 + ν) :=
      funext fun z ↦ by simp only [Function.comp_apply]; ring
    rw [hfun] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  · rw [← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg hM]
    have hdiff := (abs_rpow_sub_rpow_le (le_max_left 0 ⟪u, y⟫_ℝ) (le_max_left 0 ⟪u, x⟫_ℝ)
      hν₀.le hν₁).trans
      (Real.rpow_le_rpow (abs_nonneg _) (abs_max_zero_sub_le ⟪u, y⟫_ℝ ⟪u, x⟫_ℝ) hν₀.le)
    have hcs : |⟪u, y⟫_ℝ - ⟪u, x⟫_ℝ| ≤ ‖y - x‖ := by
      rw [← inner_sub_right]; simpa [hu] using abs_real_inner_le_norm u (y - x)
    exact mul_le_mul_of_nonneg_left
      (hdiff.trans (Real.rpow_le_rpow (abs_nonneg _) hcs hν₀.le)) hM

private def oneSidedHuber (M ε t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ ε then M * t ^ 2 / (2 * ε) else M * (t - ε / 2)

private def oneSidedHuberDeriv (M ε t : ℝ) : ℝ := M * min 1 (max 0 (t / ε))

private lemma hasDerivAt_huber_quad {M ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ M * s ^ 2 / (2 * ε)) (M * (t / ε)) t := by
  have hsq := (((hasDerivAt_id' t).fun_pow 2).const_mul M).div_const (2 * ε)
  exact (by field_simp [hε.ne']; ring : M * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1) / (2 * ε) =
    M * (t / ε)) ▸ hsq

private lemma hasDerivAt_oneSidedHuber {M ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (oneSidedHuber M ε) (oneSidedHuberDeriv M ε t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : oneSidedHuber M ε =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs; simp [oneSidedHuber, hs.le]
    have hd0 : oneSidedHuberDeriv M ε t = 0 := by
      simp [oneSidedHuberDeriv, max_eq_left (div_neg_of_neg_of_pos ht hε).le]
    rw [hd0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hd0 : oneSidedHuberDeriv M ε 0 = 0 := by simp [oneSidedHuberDeriv]
    rw [hd0, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    have hleft : HasDerivWithinAt (oneSidedHuber M ε) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun s hs ↦ by simp [oneSidedHuber, mem_Iic.1 hs]) (by simp [oneSidedHuber])
    have hright : HasDerivWithinAt (oneSidedHuber M ε) 0 (Ici 0) 0 := by
      have hquad : HasDerivAt (fun s : ℝ ↦ M * s ^ 2 / (2 * ε)) 0 0 := by
        simpa using hasDerivAt_huber_quad (M := M) hε 0
      have hev : oneSidedHuber M ε =ᶠ[𝓝[Ici 0] 0] fun s : ℝ ↦ M * s ^ 2 / (2 * ε) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε), self_mem_nhdsWithin] with s hs₁ hs₂
        rcases eq_or_lt_of_le (mem_Ici.1 hs₂) with rfl | hpos
        · simp [oneSidedHuber]
        · simp [oneSidedHuber, not_le.2 hpos, hs₁.le]
      exact hquad.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [oneSidedHuber])
    exact hleft.union hright
  · rcases lt_trichotomy t ε with htε | hteq | htε
    · have hev : oneSidedHuber M ε =ᶠ[𝓝 t] fun s : ℝ ↦ M * s ^ 2 / (2 * ε) := by
        filter_upwards [Ioo_mem_nhds ht htε] with s hs; simp [oneSidedHuber, not_le.2 hs.1, hs.2.le]
      have hdt : oneSidedHuberDeriv M ε t = M * (t / ε) := by
        simp [oneSidedHuberDeriv, max_eq_right (div_pos ht hε).le,
          min_eq_right ((div_le_one hε).2 htε.le)]
      rw [hdt]; exact (hasDerivAt_huber_quad hε t).congr_of_eventuallyEq hev
    · subst t
      have hdε : oneSidedHuberDeriv M ε ε = M := by
        rw [oneSidedHuberDeriv, div_self hε.ne']; simp
      rw [hdε, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := ε)]
      have hleft : HasDerivWithinAt (oneSidedHuber M ε) M (Iic ε) ε := by
        have hquad : HasDerivAt (fun s : ℝ ↦ M * s ^ 2 / (2 * ε)) M ε := by
          simpa [div_self hε.ne'] using hasDerivAt_huber_quad (M := M) hε ε
        have hev : oneSidedHuber M ε =ᶠ[𝓝[Iic ε] ε] fun s : ℝ ↦ M * s ^ 2 / (2 * ε) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hε), self_mem_nhdsWithin] with s hs₁ hs₂
          simp [oneSidedHuber, not_le.2 (mem_Ioi.1 hs₁), mem_Iic.1 hs₂]
        exact hquad.hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp [oneSidedHuber, not_le.2 hε])
      have hright : HasDerivWithinAt (oneSidedHuber M ε) M (Ici ε) ε := by
        have hlin : HasDerivAt (fun s : ℝ ↦ M * (s - ε / 2)) M ε := by
          simpa using ((hasDerivAt_id ε).sub_const (ε / 2)).const_mul M
        refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
        · rcases eq_or_lt_of_le (mem_Ici.1 hs) with rfl | hgt
          · simp [oneSidedHuber, not_le.2 hε]; field_simp [hε.ne']; ring
          · simp [oneSidedHuber, not_le.2 (hε.trans hgt), not_le.2 hgt]
        · simp [oneSidedHuber, not_le.2 hε]; field_simp [hε.ne']; ring
      exact hleft.union hright
    · have hev : oneSidedHuber M ε =ᶠ[𝓝 t] fun s : ℝ ↦ M * (s - ε / 2) := by
        filter_upwards [Ioi_mem_nhds htε] with s hs
        simp [oneSidedHuber, not_le.2 (hε.trans hs), not_le.2 hs]
      have hdt : oneSidedHuberDeriv M ε t = M := by
        have h1 : 1 ≤ t / ε := (one_le_div hε).2 htε.le
        simp [oneSidedHuberDeriv, max_eq_right (zero_le_one.trans h1), min_eq_left h1]
      have hlin : HasDerivAt (fun s : ℝ ↦ M * (s - ε / 2)) M t := by
        simpa using ((hasDerivAt_id t).sub_const (ε / 2)).const_mul M
      rw [hdt]; exact hlin.congr_of_eventuallyEq hev

private lemma hasHolderGradOn_zero_oneSidedHuber {M ε : ℝ} {u : E} (hM : 0 ≤ M) (hε : 0 < ε)
    (hu : ‖u‖ = 1) :
    HasHolderGradOn 0 M (fun x ↦ oneSidedHuber M ε ⟪u, x⟫_ℝ)
      (fun x ↦ oneSidedHuberDeriv M ε ⟪u, x⟫_ℝ • u) Set.univ := by
  refine ⟨le_rfl, zero_le_one, hM, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · have hcomp := (hasDerivAt_oneSidedHuber (M := M) hε ⟪u, x⟫_ℝ).comp_hasFDerivAt x
      (innerSL ℝ u).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  · rw [Real.rpow_zero, mul_one, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
    have hbd : ∀ t : ℝ, 0 ≤ oneSidedHuberDeriv M ε t ∧ oneSidedHuberDeriv M ε t ≤ M := fun t ↦
      ⟨mul_nonneg hM (le_min zero_le_one (le_max_left 0 _)),
        mul_le_of_le_one_right hM (min_le_left 1 _)⟩
    rw [abs_le]
    exact ⟨by linarith [(hbd ⟪u, y⟫_ℝ).1, (hbd ⟪u, x⟫_ℝ).2],
      by linarith [(hbd ⟪u, y⟫_ℝ).2, (hbd ⟪u, x⟫_ℝ).1]⟩

/-- Sharpness of `holderQuadraticScale`: on any nontrivial real inner product space `E`, for
every `0 ≤ ν ≤ 1`, `0 ≤ M`, `0 < τ`, and `L < holderQuadraticScale ν M τ`, there exist a globally
`(ν, M)`-Hölder-smooth pair `(f, g)` on `Set.univ` and points `x, y : E` violating the inexact
quadratic upper bound `f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 + τ / 2`. -/
theorem exists_not_inexact_quadratic_bound_of_lt [Nontrivial E] {ν M τ L : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hM : 0 ≤ M) (hτ : 0 < τ)
    (hL : L < holderQuadraticScale ν M τ) :
    ∃ (f : E → ℝ) (g : E → E) (x y : E),
      HasHolderGradOn ν M f g Set.univ ∧ HasHolderCurvatureOn ν M f g Set.univ ∧
      ¬ (f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 + τ / 2) := by
  obtain ⟨u, hu⟩ := exists_unit_vec (E := E)
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rcases hM.eq_or_lt with rfl | hM_pos
  · rw [holderQuadraticScale_zero_const hν₀] at hL
    have hnegL : 0 < -L := neg_pos.2 hL
    set r : ℝ := Real.sqrt (τ / (-L) + 1)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : r ^ 2 = τ / (-L) + 1 := Real.sq_sqrt (by positivity)
    have hg0 : HasHolderGradOn ν 0 (fun _ : E ↦ (0 : ℝ)) (fun _ : E ↦ (0 : E)) Set.univ :=
      ⟨hν₀, hν₁, le_rfl, fun x _ ↦ by simpa using hasFDerivAt_const (0 : ℝ) x,
        fun _ _ _ _ ↦ by simp⟩
    refine ⟨_, _, 0, r • u, hg0, hg0.hasHolderCurvatureOn convex_univ, ?_⟩
    rw [not_le]
    simp only [inner_zero_left, sub_zero, zero_add, norm_smul, Real.norm_of_nonneg hr_pos.le, hu,
      mul_one, hr2]
    have hmul : (L / 2) * (τ / -L + 1) + τ / 2 = L / 2 := by field_simp [hL.ne]; ring
    linarith
  · rcases hν₀.eq_or_lt with rfl | hν_pos
    · set L₀ : ℝ := holderQuadraticScale 0 M τ
      have hL₀_eq : L₀ = M ^ 2 / τ := by
        dsimp only [L₀]; rw [holderQuadraticScale_def]; norm_num; ring
      set r : ℝ := τ / M
      have hr_pos : 0 < r := div_pos hτ hM_pos
      have hgap : 0 < (L₀ - L) * r ^ 2 / M :=
        div_pos (mul_pos (sub_pos.2 hL) (sq_pos_of_pos hr_pos)) hM_pos
      set ε : ℝ := min r ((L₀ - L) * r ^ 2 / M) / 2
      have hε_pos : 0 < ε := half_pos (lt_min hr_pos hgap)
      have hε_lt_r : ε < r := (half_lt_self (lt_min hr_pos hgap)).trans_le (min_le_left _ _)
      have hε_lt_gap : ε < (L₀ - L) * r ^ 2 / M :=
        (half_lt_self (lt_min hr_pos hgap)).trans_le (min_le_right _ _)
      have hg0 := hasHolderGradOn_zero_oneSidedHuber hM_pos.le hε_pos hu
      refine ⟨_, _, 0, r • u, hg0, hg0.hasHolderCurvatureOn convex_univ, ?_⟩
      rw [not_le]
      have hf0 : oneSidedHuber M ε ⟪u, (0 : E)⟫_ℝ = 0 := by simp [oneSidedHuber]
      have hg0_val : oneSidedHuberDeriv M ε ⟪u, (0 : E)⟫_ℝ = 0 := by simp [oneSidedHuberDeriv]
      have hfr : oneSidedHuber M ε ⟪u, r • u⟫_ℝ = M * (r - ε / 2) := by
        rw [real_inner_smul_right, hu2, mul_one]
        simp [oneSidedHuber, not_le.2 hr_pos, not_le.2 hε_lt_r]
      rw [hf0, hg0_val, zero_smul, inner_zero_left, zero_add, zero_add, sub_zero, norm_smul,
        Real.norm_of_nonneg hr_pos.le, hu, mul_one, hfr]
      have hL₀r2 : (L₀ / 2) * r ^ 2 = τ / 2 := by
        rw [hL₀_eq]; dsimp only [r]; field_simp [hτ.ne', hM_pos.ne']
      have hMr : M * r = τ := mul_div_cancel₀ τ hM_pos.ne'
      have hMε : M * ε < (L₀ - L) * r ^ 2 := by
        have hm := mul_lt_mul_of_pos_left hε_lt_gap hM_pos
        rwa [mul_div_cancel₀ _ hM_pos.ne'] at hm
      linarith
    · have hgν := hasHolderGradOn_max_inner_rpow hν_pos hν₁ hM_pos.le hu
      rcases eq_or_lt_of_le hν₁ with rfl | hν_lt
      · rw [holderQuadraticScale_one] at hL
        have hdiff_pos : 0 < M - L := sub_pos.2 hL
        set r : ℝ := Real.sqrt (τ / (M - L) + 1)
        have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
        have hr2 : r ^ 2 = τ / (M - L) + 1 := Real.sq_sqrt (by positivity)
        refine ⟨_, _, 0, r • u, hgν, hgν.hasHolderCurvatureOn convex_univ, ?_⟩
        rw [not_le]
        simp only [inner_zero_right, max_self, Real.zero_rpow (by norm_num : (1 : ℝ) + 1 ≠ 0),
          mul_zero, Real.zero_rpow one_ne_zero, zero_smul, inner_zero_left, zero_add, sub_zero,
          norm_smul, Real.norm_of_nonneg hr_pos.le, hu, mul_one, real_inner_smul_right, hu2,
          max_eq_right hr_pos.le]
        rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, hr2]
        have hcalc : (M / 2) * (τ / (M - L) + 1) - ((L / 2) * (τ / (M - L) + 1) + τ / 2) =
            (M - L) / 2 := by field_simp [hdiff_pos.ne']; ring
        linarith
      · obtain ⟨r, hr_pos, hr_eq⟩ :=
          exists_holder_rpow_eq_quadratic_add_half hν_pos.le hν_lt hM_pos hτ
        refine ⟨_, _, 0, r • u, hgν, hgν.hasHolderCurvatureOn convex_univ, ?_⟩
        rw [not_le]
        have h1p_ne : (1 : ℝ) + ν ≠ 0 := by linarith
        simp only [inner_zero_right, max_self, Real.zero_rpow h1p_ne, mul_zero,
          Real.zero_rpow hν_pos.ne', zero_smul, inner_zero_left, zero_add, sub_zero, norm_smul,
          Real.norm_of_nonneg hr_pos.le, hu, mul_one, real_inner_smul_right, hu2,
          max_eq_right hr_pos.le]
        have hstrict : (L / 2) * r ^ 2 < (holderQuadraticScale ν M τ / 2) * r ^ 2 :=
          mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hr_pos)
        linarith

end Witnesses

end Optimization

end
