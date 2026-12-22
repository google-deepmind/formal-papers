/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Unconstrained Smooth Convex Gradient Descent and Parametric Stability

Given a real inner product space `H` (without completeness or finite-dimensionality assumptions
unless Hilbert adjoints or `HasGradientAt` are explicitly invoked), a differentiable objective
`f : H → ℝ` with gradient field `g : H → H`, and step size `h : ℝ`, this module develops explicit
constant-step gradient descent `x_{k + 1} = x_k - h • g x_k`, its unification with zero-regularizer
proximal-gradient splitting, sublinear `O(1 / k)` objective convergence, finite-horizon parametric
regularity (`ContinuousOn`, `DifferentiableOn`, `ContDiffOn`), and specialization to parameterized
positive-semidefinite quadratic objectives.

## Main declarations

* `Optimization.gradDescentStep`, `Optimization.gradDescentIter`,
  `Optimization.gradDescentStep_eq_proxGradStep_zero`,
  `Optimization.gradDescentIter_eq_proxGradIter_zero`:
  explicit gradient-descent operator, iterate recursion, and zero-regularizer proximal unification.
* `apply_gradDescentStep_le`, `apply_gradDescentIter_succ_le`,
  `antitone_apply_gradDescentIter`, `two_mul_apply_gradDescentStep_sub_le`,
  `apply_gradDescentIter_sub_le_sub_div`, `apply_gradDescentIter_sub_le`,
  `Optimization.apply_gradDescentIter_sub_le_of_le_one_div`,
  `Optimization.apply_gradDescentIter_sub_le_of_lt_one_div`,
  `Optimization.hasLipschitzGrad_of_hasGradientAt`,
  `apply_gradDescentIter_sub_le_via_proxGradIter`: smooth descent, convex three-point
  inequality, and `O(1 / k)` suboptimality decay `‖x₀ - y‖ ^ 2 / (2 * k * h)`.
* `Optimization.continuousOn_gradDescentIter`, `Optimization.continuous_gradDescentIter`,
  `Optimization.differentiableOn_gradDescentIter`, `Optimization.differentiable_gradDescentIter`,
  `Optimization.contDiffOn_gradDescentIter`, `Optimization.contDiff_gradDescentIter`: finite-horizon
  parametric `C^0`, Fréchet differentiability, and `C^n` stability of `gradDescentIter`.
* `Optimization.affineQuadObj`, `Optimization.affineQuadGrad`,
  `Optimization.hasFDerivAt_affineQuadObj`, `Optimization.hasGradientAt_affineQuadObj`,
  `Optimization.convexOn_affineQuadObj`, `Optimization.hasLipschitzGrad_affineQuadObj`,
  `Optimization.affineQuadObj_gradDescentIter_sub_le`,
  `Optimization.continuousOn_gradDescentIter_affineQuadGrad`,
  `Optimization.differentiableOn_gradDescentIter_affineQuadGrad`,
  `Optimization.contDiffOn_gradDescentIter_affineQuadGrad`,
  `Optimization.continuousOn_toEuclideanLin_toContinuousLinearMap`,
  `Optimization.continuous_toEuclideanLin_toContinuousLinearMap`,
  `Optimization.differentiableOn_toEuclideanLin_toContinuousLinearMap`,
  `Optimization.differentiable_toEuclideanLin_toContinuousLinearMap`,
  `Optimization.contDiffOn_toEuclideanLin_toContinuousLinearMap`,
  `Optimization.contDiff_toEuclideanLin_toContinuousLinearMap`,
  `Optimization.isSelfAdjoint_toEuclideanLin_toContinuousLinearMap_iff`,
  `Optimization.inner_toEuclideanLin_toContinuousLinearMap_nonneg`: PSD quadratic objectives,
  parametric
  quadratic gradient descent, and entrywise Euclidean-matrix bridges.
* `Optimization.exists_nontrivial_gradDescentIter_sub_lt`,
  `Optimization.not_affineQuadObj_gradDescentIter_sub_le_of_half_lt_step`: active nontrivial descent
  witness and step-size factor-`2` sharpness counterexample on `ℝ`.

## References

* Nathan Gaby, Xiaojing Ye, Haomin Zhou, *Neural Control of Parametric Solutions for
  High-dimensional Evolution PDEs*, arXiv:2302.00045 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace Optimization

open TauCeti

/-! ### Explicit gradient-descent step, iterates, and proximal-gradient unification -/

section GradDescentMinimal

variable {E : Type*} [Sub E] [SMul ℝ E]

/-- Explicit gradient-descent step `x - h • g x` along vector field `g : E → E` with step size
`h : ℝ`. -/
def gradDescentStep (g : E → E) (h : ℝ) (x : E) : E := x - h • g x

/-- Unapplied defining formula for `Optimization.gradDescentStep`. -/
theorem gradDescentStep_def (g : E → E) (h : ℝ) :
    gradDescentStep g h = fun x ↦ x - h • g x := rfl

/-- Pointwise evaluation formula for `Optimization.gradDescentStep`. -/
@[simp, grind =] theorem gradDescentStep_apply (g : E → E) (h : ℝ) (x : E) :
    gradDescentStep g h x = x - h • g x := rfl

/-- Constant-step explicit gradient-descent iterate sequence `x_{k + 1} = gradDescentStep g h x_k`
starting from `x₀ : E`. -/
def gradDescentIter (g : E → E) (h : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => gradDescentStep g h (gradDescentIter g h x₀ k)

/-- Initial iterate `gradDescentIter g h x₀ 0 = x₀`. -/
@[simp, grind =] theorem gradDescentIter_zero (g : E → E) (h : ℝ) (x₀ : E) :
    gradDescentIter g h x₀ 0 = x₀ := rfl

/-- Successor recursion `gradDescentIter g h x₀ (k + 1) = gradDescentStep g h (...)`. -/
@[simp, grind =] theorem gradDescentIter_succ (g : E → E) (h : ℝ) (x₀ : E) (k : ℕ) :
    gradDescentIter g h x₀ (k + 1) = gradDescentStep g h (gradDescentIter g h x₀ k) := rfl

/-- Structural `Nat.casesOn` characterization of `Optimization.gradDescentIter`. -/
theorem gradDescentIter_def (g : E → E) (h : ℝ) (x₀ : E) (k : ℕ) :
    gradDescentIter g h x₀ k =
      Nat.casesOn k x₀ (fun m ↦ gradDescentStep g h (gradDescentIter g h x₀ m)) := by
  cases k <;> rfl

/-- Equivalence between `gradDescentIter g h x₀ k` and `(gradDescentStep g h)^[k] x₀`. -/
theorem gradDescentIter_eq_iterate (g : E → E) (h : ℝ) (x₀ : E) (k : ℕ) :
    gradDescentIter g h x₀ k = (gradDescentStep g h)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gradDescentIter_succ, Function.iterate_succ_apply', ih]

end GradDescentMinimal

section GradDescentModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- At zero step size `h = 0`, `gradDescentStep g 0 x` fixes `x`. -/
theorem gradDescentStep_zero_step (g : E → E) (x : E) : gradDescentStep g 0 x = x := by simp

/-- Along the zero vector field `0`, `gradDescentStep 0 h x` fixes `x`. -/
theorem gradDescentStep_zero_grad (h : ℝ) (x : E) : gradDescentStep 0 h x = x := by simp

/-- At zero step size `h = 0`, every iterate `gradDescentIter g 0 x₀ k` equals `x₀`. -/
@[simp, grind =] theorem gradDescentIter_zero_step (g : E → E) (x₀ : E) (k : ℕ) :
    gradDescentIter g 0 x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gradDescentIter_succ, ih, gradDescentStep_zero_step]

/-- Along the zero vector field `0`, every iterate `gradDescentIter 0 h x₀ k` equals `x₀`. -/
@[simp, grind =] theorem gradDescentIter_zero_grad (h : ℝ) (x₀ : E) (k : ℕ) :
    gradDescentIter 0 h x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gradDescentIter_succ, ih, gradDescentStep_zero_grad]

end GradDescentModule

section ProxGradUnification

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- For `0 ≤ h`, `gradDescentStep g h x` coincides with `proxGradStep g 0 ⟨h, hh⟩ x`. -/
theorem gradDescentStep_eq_proxGradStep_zero (g : H → H) {h : ℝ} (hh : 0 ≤ h) (x : H) :
    gradDescentStep g h x = proxGradStep g 0 (⟨h, hh⟩ : ℝ≥0) x := by
  let γ : ℝ≥0 := ⟨h, hh⟩
  change gradDescentStep g h x = proxGradStep g 0 γ x
  rw [proxGradStep_zero_regularizer, gradDescentStep_apply]; rfl

/-- For `0 ≤ h`, `gradDescentIter g h x₀ k` coincides with `proxGradIter g 0 ⟨h, hh⟩ x₀ k`. -/
theorem gradDescentIter_eq_proxGradIter_zero (g : H → H) {h : ℝ} (hh : 0 ≤ h) (x₀ : H) (k : ℕ) :
    gradDescentIter g h x₀ k = proxGradIter g 0 (⟨h, hh⟩ : ℝ≥0) x₀ k := by
  let γ : ℝ≥0 := ⟨h, hh⟩
  change gradDescentIter g h x₀ k = proxGradIter g 0 γ x₀ k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gradDescentIter_succ, proxGradIter_succ, ih]
    exact gradDescentStep_eq_proxGradStep_zero g hh _

end ProxGradUnification

/-! ### Smooth descent, convex three-point inequality, and `O(1 / k)` convergence -/

section SmoothConvexDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma toDual_eq_innerSL [CompleteSpace H] (v : H) :
    InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by ext w; simp

/-- **One-step smooth descent without convexity.** -/
theorem apply_gradDescentStep_le {f : H → ℝ} {g : H → H} {L : ℝ}
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2) (h : ℝ) (x : H) :
    f (gradDescentStep g h x) ≤ f x - h * (1 - h * L / 2) * ‖g x‖ ^ 2 := by
  have hsm := hsmooth x (gradDescentStep g h x)
  have hdiff : gradDescentStep g h x - x = -(h • g x) := by
    rw [gradDescentStep_apply, sub_sub_cancel_left]
  have hin : ⟪g x, gradDescentStep g h x - x⟫_ℝ = -h * ‖g x‖ ^ 2 := by
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnsq : ‖gradDescentStep g h x - x‖ ^ 2 = h ^ 2 * ‖g x‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hin, hnsq] at hsm; linarith

/-- `HasLipschitzGrad` form of one-step smooth descent without convexity. -/
theorem apply_gradDescentStep_le_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : HasLipschitzGrad L f g) (h : ℝ) (x : H) :
    f (gradDescentStep g h x) ≤ f x - h * (1 - h * L / 2) * ‖g x‖ ^ 2 :=
  apply_gradDescentStep_le hsmooth.apply_le_add_inner_add_div_norm_sq h x

/-- **Monotonicity of gradient-descent objective values** under `0 ≤ h` and `h * L ≤ 2`. -/
theorem apply_gradDescentIter_succ_le {f : H → ℝ} {g : H → H} {L h : ℝ}
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hh : 0 ≤ h) (hhL : h * L ≤ 2) (x₀ : H) (k : ℕ) :
    f (gradDescentIter g h x₀ (k + 1)) ≤ f (gradDescentIter g h x₀ k) := by
  rw [gradDescentIter_succ]
  have hstep := apply_gradDescentStep_le hsmooth h (gradDescentIter g h x₀ k)
  have hfac : 0 ≤ h * (1 - h * L / 2) * ‖g (gradDescentIter g h x₀ k)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hh (by linarith)) (sq_nonneg _)
  linarith

/-- Global antitonicity of `k ↦ f (gradDescentIter g h x₀ k)` under `0 ≤ h` and `h * L ≤ 2`. -/
theorem antitone_apply_gradDescentIter {f : H → ℝ} {g : H → H} {L h : ℝ}
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hh : 0 ≤ h) (hhL : h * L ≤ 2) (x₀ : H) :
    Antitone (fun k ↦ f (gradDescentIter g h x₀ k)) :=
  antitone_nat_of_succ_le (apply_gradDescentIter_succ_le hsmooth hh hhL x₀)

/-- `HasLipschitzGrad` form of `apply_gradDescentIter_succ_le`. -/
theorem apply_gradDescentIter_succ_le_of_hasLipschitzGrad {L h : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : HasLipschitzGrad L f g) (hh : 0 ≤ h) (hhL : h * L ≤ 2) (x₀ : H) (k : ℕ) :
    f (gradDescentIter g h x₀ (k + 1)) ≤ f (gradDescentIter g h x₀ k) :=
  apply_gradDescentIter_succ_le hsmooth.apply_le_add_inner_add_div_norm_sq hh hhL x₀ k

/-- `HasLipschitzGrad` form of `antitone_apply_gradDescentIter`. -/
theorem antitone_apply_gradDescentIter_of_hasLipschitzGrad {L h : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : HasLipschitzGrad L f g) (hh : 0 ≤ h) (hhL : h * L ≤ 2) (x₀ : H) :
    Antitone (fun k ↦ f (gradDescentIter g h x₀ k)) :=
  antitone_apply_gradDescentIter hsmooth.apply_le_add_inner_add_div_norm_sq hh hhL x₀

/-- **Convex three-point gradient-descent inequality** under `0 ≤ h` and `h * L ≤ 1`. -/
theorem two_mul_apply_gradDescentStep_sub_le {f : H → ℝ} {g : H → H} {L h : ℝ}
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hconv : ∀ u v : H, f u + ⟪g u, v - u⟫_ℝ ≤ f v) (hh : 0 ≤ h) (hhL : h * L ≤ 1) (x y : H) :
    2 * h * (f (gradDescentStep g h x) - f y) ≤
      ‖x - y‖ ^ 2 - ‖gradDescentStep g h x - y‖ ^ 2 := by
  have hdesc := apply_gradDescentStep_le hsmooth h x
  have hsup := hconv x y
  rw [show y - x = -(x - y) by abel, inner_neg_right] at hsup
  have hmul := mul_le_mul_of_nonneg_left (show f (gradDescentStep g h x) - f y ≤
      ⟪g x, x - y⟫_ℝ - h * (1 - h * L / 2) * ‖g x‖ ^ 2 by linarith) (mul_nonneg zero_le_two hh)
  have hexp : ‖gradDescentStep g h x - y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * h * ⟪g x, x - y⟫_ℝ + h ^ 2 * ‖g x‖ ^ 2 := by
    rw [gradDescentStep_apply, show x - h • g x - y = (x - y) - h • g x by abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - y) (g x),
      norm_smul, Real.norm_of_nonneg hh, mul_pow]; ring
  have hdrop : 0 ≤ (1 - h * L) * (h ^ 2 * ‖g x‖ ^ 2) :=
    mul_nonneg (sub_nonneg.2 hhL) (mul_nonneg (sq_nonneg h) (sq_nonneg _))
  linarith

/-- `HasLipschitzGrad` + `ConvexOn` form of `two_mul_apply_gradDescentStep_sub_le`. -/
theorem two_mul_apply_gradDescentStep_sub_le_of_hasLipschitzGrad {L h : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : HasLipschitzGrad L f g) (hconv : ConvexOn ℝ Set.univ f)
    (hh : 0 ≤ h) (hhL : h * L ≤ 1) (x y : H) :
    2 * h * (f (gradDescentStep g h x) - f y) ≤
      ‖x - y‖ ^ 2 - ‖gradDescentStep g h x - y‖ ^ 2 :=
  two_mul_apply_gradDescentStep_sub_le hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v) hh hhL x y

/-- Bridge from `ConvexOn` and `HasFDerivAt` to `two_mul_apply_gradDescentStep_sub_le`. -/
theorem two_mul_apply_gradDescentStep_sub_le_of_hasFDerivAt {f : H → ℝ} {g : H → H} {L h : ℝ}
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hconv : ConvexOn ℝ Set.univ f) (hd : ∀ u : H, HasFDerivAt f (innerSL ℝ (g u)) u)
    (hh : 0 ≤ h) (hhL : h * L ≤ 1) (x y : H) :
    2 * h * (f (gradDescentStep g h x) - f y) ≤
      ‖x - y‖ ^ 2 - ‖gradDescentStep g h x - y‖ ^ 2 :=
  two_mul_apply_gradDescentStep_sub_le hsmooth
    (fun u v ↦ hconv.add_inner_le_of_hasFDerivAt (hd u) v) hh hhL x y

/-- Bridge from `ConvexOn` and `HasGradientAt` to `two_mul_apply_gradDescentStep_sub_le`. -/
theorem two_mul_apply_gradDescentStep_sub_le_of_hasGradientAt [CompleteSpace H]
    {f : H → ℝ} {g : H → H} {L h : ℝ}
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hconv : ConvexOn ℝ Set.univ f) (hg : ∀ u : H, HasGradientAt f (g u) u)
    (hh : 0 ≤ h) (hhL : h * L ≤ 1) (x y : H) :
    2 * h * (f (gradDescentStep g h x) - f y) ≤
      ‖x - y‖ ^ 2 - ‖gradDescentStep g h x - y‖ ^ 2 :=
  two_mul_apply_gradDescentStep_sub_le_of_hasFDerivAt hsmooth hconv
    (fun u ↦ toDual_eq_innerSL (g u) ▸ (hasGradientAt_iff_hasFDerivAt.1 (hg u))) hh hhL x y

/-- **Refined `O(1 / k)` smooth convex gradient-descent rate** (`1 ≤ k`, `0 < h`, `h * L ≤ 1`). -/
theorem apply_gradDescentIter_sub_le_sub_div {f : H → ℝ} {g : H → H} {L h : ℝ}
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hconv : ∀ u v : H, f u + ⟪g u, v - u⟫_ℝ ≤ f v)
    (hh : 0 < h) (hhL : h * L ≤ 1) (x₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤
      (‖x₀ - y‖ ^ 2 - ‖gradDescentIter g h x₀ k - y‖ ^ 2) / (2 * (k : ℝ) * h) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hanti := antitone_apply_gradDescentIter hsmooth hh.le (by linarith) x₀
  have htel : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, 2 * h * (f (gradDescentIter g h x₀ (j + 1)) - f y)) ≤
        ‖x₀ - y‖ ^ 2 - ‖gradDescentIter g h x₀ n - y‖ ^ 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, gradDescentIter_succ]
      linarith [two_mul_apply_gradDescentStep_sub_le hsmooth hconv hh.le hhL
        (gradDescentIter g h x₀ n) y]
  have hlow : (k : ℝ) * (2 * h * (f (gradDescentIter g h x₀ k) - f y)) ≤
      ∑ j ∈ Finset.range k, 2 * h * (f (gradDescentIter g h x₀ (j + 1)) - f y) := by
    have hconst : ∑ _j ∈ Finset.range k, 2 * h * (f (gradDescentIter g h x₀ k) - f y) =
        (k : ℝ) * (2 * h * (f (gradDescentIter g h x₀ k) - f y)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hconst]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hfk : f (gradDescentIter g h x₀ k) ≤ f (gradDescentIter g h x₀ (j + 1)) :=
      hanti (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [le_div_iff₀ (by positivity)]; linarith [htel k]

/-- **Sublinear `O(1 / k)` smooth convex gradient-descent convergence rate.** -/
theorem apply_gradDescentIter_sub_le {f : H → ℝ} {g : H → H} {L h : ℝ}
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hconv : ∀ u v : H, f u + ⟪g u, v - u⟫_ℝ ≤ f v)
    (hh : 0 < h) (hhL : h * L ≤ 1) (x₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤ ‖x₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  exact (apply_gradDescentIter_sub_le_sub_div hsmooth hconv hh hhL x₀ y hk).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity))

/-- `HasLipschitzGrad` + `ConvexOn` form of `apply_gradDescentIter_sub_le_sub_div`. -/
theorem apply_gradDescentIter_sub_le_sub_div_of_hasLipschitzGrad {L h : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : HasLipschitzGrad L f g) (hconv : ConvexOn ℝ Set.univ f)
    (hh : 0 < h) (hhL : h * L ≤ 1) (x₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤
      (‖x₀ - y‖ ^ 2 - ‖gradDescentIter g h x₀ k - y‖ ^ 2) / (2 * (k : ℝ) * h) :=
  apply_gradDescentIter_sub_le_sub_div hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v) hh hhL x₀ y hk

/-- `HasLipschitzGrad` + `ConvexOn` form of `apply_gradDescentIter_sub_le`. -/
theorem apply_gradDescentIter_sub_le_of_hasLipschitzGrad {L h : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : HasLipschitzGrad L f g) (hconv : ConvexOn ℝ Set.univ f)
    (hh : 0 < h) (hhL : h * L ≤ 1) (x₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤ ‖x₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) :=
  apply_gradDescentIter_sub_le hsmooth.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt u) v) hh hhL x₀ y hk

/-- Reciprocal step-size corollary (`0 < L`, `0 < h`, `h ≤ 1 / L`). -/
theorem apply_gradDescentIter_sub_le_of_le_one_div {L h : ℝ} {f : H → ℝ}
    {g : H → H} (hsmooth : HasLipschitzGrad L f g) (hconv : ConvexOn ℝ Set.univ f)
    (hL : 0 < L) (hh0 : 0 < h) (hh : h ≤ 1 / L) (x₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤ ‖x₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) :=
  apply_gradDescentIter_sub_le_of_hasLipschitzGrad hsmooth hconv hh0 ((le_div_iff₀ hL).1 hh) x₀ y hk

/-- Strict reciprocal step-size corollary (`0 < L`, `0 < h`, `h < 1 / L`). -/
theorem apply_gradDescentIter_sub_le_of_lt_one_div {L h : ℝ} {f : H → ℝ}
    {g : H → H} (hsmooth : HasLipschitzGrad L f g) (hconv : ConvexOn ℝ Set.univ f)
    (hL : 0 < L) (hh0 : 0 < h) (hh : h < 1 / L) (x₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤ ‖x₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) :=
  apply_gradDescentIter_sub_le_of_le_one_div hsmooth hconv hL hh0 hh.le x₀ y hk

/-- Constructing `HasLipschitzGrad L f g` from `HasGradientAt f (g x) x` and Lipschitz `g`. -/
theorem hasLipschitzGrad_of_hasGradientAt [CompleteSpace H] {L : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 ≤ L) (hg : ∀ x : H, HasGradientAt f (g x) x)
    (hlip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) : HasLipschitzGrad L f g :=
  ⟨hL, fun x ↦ toDual_eq_innerSL (g x) ▸ (hasGradientAt_iff_hasFDerivAt.1 (hg x)), hlip⟩

/-- `HasGradientAt` form of the `O(1 / k)` smooth convex gradient-descent rate. -/
theorem apply_gradDescentIter_sub_le_of_hasGradientAt [CompleteSpace H]
    {L h : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 ≤ L) (hconv : ConvexOn ℝ Set.univ f)
    (hg : ∀ x : H, HasGradientAt f (g x) x) (hlip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hh : 0 < h) (hhL : h * L ≤ 1) (x₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤ ‖x₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) :=
  apply_gradDescentIter_sub_le_of_hasLipschitzGrad
    (hasLipschitzGrad_of_hasGradientAt hL hg hlip) hconv hh hhL x₀ y hk

/-- Evaluating `compositeObj f 0` along `proxGradIter g 0` gives `f (gradDescentIter ...)`. -/
theorem compositeObj_proxGradIter_zero_eq_apply_gradDescentIter (f : H → ℝ) (g : H → H)
    {h : ℝ} (hh : 0 ≤ h) (x₀ : H) (k : ℕ) :
    compositeObj f 0 (proxGradIter g 0 (⟨h, hh⟩ : ℝ≥0) x₀ k) = f (gradDescentIter g h x₀ k) := by
  rw [compositeObj_zero_right, ← gradDescentIter_eq_proxGradIter_zero g hh x₀ k]

/-- Bridge recovering `apply_gradDescentIter_sub_le` on `[CompleteSpace H]` from `ψ = 0`. -/
theorem apply_gradDescentIter_sub_le_via_proxGradIter [CompleteSpace H]
    {f : H → ℝ} {g : H → H} {L h : ℝ}
    (hsmooth : ∀ u v : H, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2)
    (hconv : ∀ u v : H, f u + ⟪g u, v - u⟫_ℝ ≤ f v)
    (hh : 0 < h) (hhL : h * L ≤ 1) (x₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    f (gradDescentIter g h x₀ k) - f y ≤ ‖x₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) := by
  let γ : ℝ≥0 := ⟨h, hh.le⟩
  have hepi : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := by
    have hset : {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} = Set.univ ×ˢ Ici (0 : ℝ) := by
      ext ⟨u, r⟩; simp
    rw [hset]; exact convex_univ.prod (convex_Ici 0)
  have hprox := compositeObj_proxGradIter_sub_le (f := f) (ψ := 0) (γ := γ) (z := y)
    (isProper_coe (fun _ : H ↦ (0 : ℝ))) lowerSemicontinuous_const hepi (NNReal.coe_pos.1 hh)
    hsmooth hconv hhL x₀ (EReal.coe_ne_top (0 : ℝ)) hk
  rw [compositeObj_proxGradIter_zero_eq_apply_gradDescentIter f g hh.le x₀ k,
    compositeObj_zero_right, show 2 * (γ : ℝ) * (k : ℝ) = 2 * (k : ℝ) * h by
      change 2 * h * (k : ℝ) = 2 * (k : ℝ) * h; ring] at hprox
  exact hprox

end SmoothConvexDescent

/-! ### Finite-horizon parametric `C^0`, `C^1`, and `C^n` stability of `gradDescentIter` -/

section ParametricContinuous

variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
  [AddCommGroup E] [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E]

/-- **Parametric `ContinuousOn` stability of `gradDescentIter`.** -/
theorem continuousOn_gradDescentIter {S : Set P} {g : P → E → E} {x₀ : P → E}
    (hg : ContinuousOn (fun p : P × E ↦ g p.1 p.2) (S ×ˢ Set.univ))
    (hx₀ : ContinuousOn x₀ S) (h : ℝ) (k : ℕ) :
    ContinuousOn (fun θ ↦ gradDescentIter (g θ) h (x₀ θ) k) S := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    simp only [gradDescentIter_succ, gradDescentStep_apply]
    exact ih.sub (continuousOn_const.smul
      (hg.comp (continuousOn_id.prodMk ih) (fun θ hθ ↦ ⟨hθ, mem_univ _⟩)))

/-- Constant-initialization form of `continuousOn_gradDescentIter`. -/
theorem continuousOn_gradDescentIter_const {S : Set P} {g : P → E → E}
    (hg : ContinuousOn (fun p : P × E ↦ g p.1 p.2) (S ×ˢ Set.univ)) (h : ℝ) (x₀ : E) (k : ℕ) :
    ContinuousOn (fun θ ↦ gradDescentIter (g θ) h x₀ k) S :=
  continuousOn_gradDescentIter hg continuousOn_const h k

/-- **Global parametric continuity of `gradDescentIter`.** -/
theorem continuous_gradDescentIter {g : P → E → E} {x₀ : P → E}
    (hg : Continuous (fun p : P × E ↦ g p.1 p.2)) (hx₀ : Continuous x₀) (h : ℝ) (k : ℕ) :
    Continuous (fun θ ↦ gradDescentIter (g θ) h (x₀ θ) k) :=
  continuousOn_univ.1 (continuousOn_gradDescentIter hg.continuousOn hx₀.continuousOn h k)

/-- Constant-initialization form of `continuous_gradDescentIter`. -/
theorem continuous_gradDescentIter_const {g : P → E → E}
    (hg : Continuous (fun p : P × E ↦ g p.1 p.2)) (h : ℝ) (x₀ : E) (k : ℕ) :
    Continuous (fun θ ↦ gradDescentIter (g θ) h x₀ k) :=
  continuous_gradDescentIter hg continuous_const h k

end ParametricContinuous

section ParametricSmooth

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Parametric `DifferentiableOn` stability of `gradDescentIter`.** -/
theorem differentiableOn_gradDescentIter {S : Set P} {g : P → E → E} {x₀ : P → E}
    (hg : DifferentiableOn ℝ (fun p : P × E ↦ g p.1 p.2) (S ×ˢ Set.univ))
    (hx₀ : DifferentiableOn ℝ x₀ S) (h : ℝ) (k : ℕ) :
    DifferentiableOn ℝ (fun θ ↦ gradDescentIter (g θ) h (x₀ θ) k) S := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    simp only [gradDescentIter_succ, gradDescentStep_apply]
    exact ih.sub ((hg.comp (differentiableOn_id.prodMk ih)
      (fun θ hθ ↦ ⟨hθ, mem_univ _⟩)).const_smul h)

/-- Constant-initialization form of `differentiableOn_gradDescentIter`. -/
theorem differentiableOn_gradDescentIter_const {S : Set P} {g : P → E → E}
    (hg : DifferentiableOn ℝ (fun p : P × E ↦ g p.1 p.2) (S ×ˢ Set.univ)) (h : ℝ) (x₀ : E) (k : ℕ) :
    DifferentiableOn ℝ (fun θ ↦ gradDescentIter (g θ) h x₀ k) S :=
  differentiableOn_gradDescentIter hg (differentiableOn_const x₀) h k

/-- **Global parametric Fréchet differentiability of `gradDescentIter`.** -/
theorem differentiable_gradDescentIter {g : P → E → E} {x₀ : P → E}
    (hg : Differentiable ℝ (fun p : P × E ↦ g p.1 p.2)) (hx₀ : Differentiable ℝ x₀)
    (h : ℝ) (k : ℕ) :
    Differentiable ℝ (fun θ ↦ gradDescentIter (g θ) h (x₀ θ) k) :=
  differentiableOn_univ.1
    (differentiableOn_gradDescentIter hg.differentiableOn hx₀.differentiableOn h k)

/-- Constant-initialization form of `differentiable_gradDescentIter`. -/
theorem differentiable_gradDescentIter_const {g : P → E → E}
    (hg : Differentiable ℝ (fun p : P × E ↦ g p.1 p.2)) (h : ℝ) (x₀ : E) (k : ℕ) :
    Differentiable ℝ (fun θ ↦ gradDescentIter (g θ) h x₀ k) :=
  differentiable_gradDescentIter hg (differentiable_const x₀) h k

/-- **Parametric `ContDiffOn` stability of `gradDescentIter`.** -/
theorem contDiffOn_gradDescentIter {n : ℕ∞ω} {S : Set P} {g : P → E → E} {x₀ : P → E}
    (hg : ContDiffOn ℝ n (fun p : P × E ↦ g p.1 p.2) (S ×ˢ Set.univ))
    (hx₀ : ContDiffOn ℝ n x₀ S) (h : ℝ) (k : ℕ) :
    ContDiffOn ℝ n (fun θ ↦ gradDescentIter (g θ) h (x₀ θ) k) S := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    simp only [gradDescentIter_succ, gradDescentStep_apply]
    exact ih.sub (contDiffOn_const.smul
      (hg.comp (contDiffOn_id.prodMk ih) (fun θ hθ ↦ ⟨hθ, mem_univ _⟩)))

/-- Constant-initialization form of `contDiffOn_gradDescentIter`. -/
theorem contDiffOn_gradDescentIter_const {n : ℕ∞ω} {S : Set P} {g : P → E → E}
    (hg : ContDiffOn ℝ n (fun p : P × E ↦ g p.1 p.2) (S ×ˢ Set.univ)) (h : ℝ) (x₀ : E) (k : ℕ) :
    ContDiffOn ℝ n (fun θ ↦ gradDescentIter (g θ) h x₀ k) S :=
  contDiffOn_gradDescentIter hg contDiffOn_const h k

/-- **Global `C^n` parametric smoothness of `gradDescentIter`.** -/
theorem contDiff_gradDescentIter {n : ℕ∞ω} {g : P → E → E} {x₀ : P → E}
    (hg : ContDiff ℝ n (fun p : P × E ↦ g p.1 p.2)) (hx₀ : ContDiff ℝ n x₀) (h : ℝ) (k : ℕ) :
    ContDiff ℝ n (fun θ ↦ gradDescentIter (g θ) h (x₀ θ) k) :=
  contDiffOn_univ.1 (contDiffOn_gradDescentIter hg.contDiffOn hx₀.contDiffOn h k)

/-- Constant-initialization form of `contDiff_gradDescentIter`. -/
theorem contDiff_gradDescentIter_const {n : ℕ∞ω} {g : P → E → E}
    (hg : ContDiff ℝ n (fun p : P × E ↦ g p.1 p.2)) (h : ℝ) (x₀ : E) (k : ℕ) :
    ContDiff ℝ n (fun θ ↦ gradDescentIter (g θ) h x₀ k) :=
  contDiff_gradDescentIter hg contDiff_const h k

end ParametricSmooth

/-! ### Parameterized positive-semidefinite quadratic objectives and Euclidean matrix bridges -/

section AffineQuadGradDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Gradient field `affineQuadGrad A b w = 2 • (A w - b)` associated with the quadratic objective
`w ↦ ⟪A w, w⟫_ℝ - 2 * ⟪b, w⟫_ℝ + c` for self-adjoint `A : H →L[ℝ] H`. -/
def affineQuadGrad (A : H →L[ℝ] H) (b : H) (w : H) : H := (2 : ℝ) • (A w - b)

/-- Unapplied defining formula for `Optimization.affineQuadGrad`. -/
theorem affineQuadGrad_def (A : H →L[ℝ] H) (b : H) :
    affineQuadGrad A b = fun w ↦ (2 : ℝ) • (A w - b) := rfl

/-- Pointwise evaluation formula for `Optimization.affineQuadGrad`. -/
@[simp, grind =] theorem affineQuadGrad_apply (A : H →L[ℝ] H) (b : H) (w : H) :
    affineQuadGrad A b w = (2 : ℝ) • (A w - b) := rfl

/-- Value of `affineQuadGrad A b` at the origin `w = 0`. -/
theorem affineQuadGrad_zero (A : H →L[ℝ] H) (b : H) :
    affineQuadGrad A b 0 = -((2 : ℝ) • b) := by simp

/-- When `A = 0` and `b = 0`, `affineQuadGrad 0 0` vanishes identically. -/
theorem affineQuadGrad_zero_left (w : H) : affineQuadGrad (0 : H →L[ℝ] H) 0 w = 0 := by simp

end AffineQuadGradDefs

section AffineQuadObjCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic objective `affineQuadObj A b c w = ⟪A w, w⟫_ℝ - 2 * ⟪b, w⟫_ℝ + c` on `H`. -/
def affineQuadObj (A : H →L[ℝ] H) (b : H) (c : ℝ) (w : H) : ℝ :=
  ⟪A w, w⟫_ℝ - 2 * ⟪b, w⟫_ℝ + c

/-- Unapplied defining formula for `Optimization.affineQuadObj`. -/
theorem affineQuadObj_def (A : H →L[ℝ] H) (b : H) (c : ℝ) :
    affineQuadObj A b c = fun w ↦ ⟪A w, w⟫_ℝ - 2 * ⟪b, w⟫_ℝ + c := rfl

/-- Pointwise evaluation formula for `Optimization.affineQuadObj`. -/
@[simp, grind =] theorem affineQuadObj_apply (A : H →L[ℝ] H) (b : H) (c : ℝ) (w : H) :
    affineQuadObj A b c w = ⟪A w, w⟫_ℝ - 2 * ⟪b, w⟫_ℝ + c := rfl

/-- Value of `affineQuadObj A b c` at the origin `w = 0` equals `c`. -/
theorem affineQuadObj_zero (A : H →L[ℝ] H) (b : H) (c : ℝ) : affineQuadObj A b c 0 = c := by simp

/-- When `A = 0` and `b = 0`, `affineQuadObj 0 0 c` is identically constant `c`. -/
theorem affineQuadObj_zero_left (c : ℝ) (w : H) :
    affineQuadObj (0 : H →L[ℝ] H) 0 c w = c := by simp

/-- Fréchet derivative of `affineQuadObj A b c` for a symmetric continuous linear operator `A`
(without requiring completeness of `H`). -/
theorem hasFDerivAt_affineQuadObj_of_isSymmetric {A : H →L[ℝ] H}
    (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (b : H) (c : ℝ) (w : H) :
    HasFDerivAt (affineQuadObj A b c) (innerSL ℝ (affineQuadGrad A b w)) w := by
  have hquad := (A.hasFDerivAt (x := w)).inner ℝ (hasFDerivAt_id w)
  have hlin : HasFDerivAt (fun u : H ↦ 2 * ⟪b, u⟫_ℝ) ((2 : ℝ) • innerSL ℝ b) w := by
    simpa only [innerSL_apply_apply] using ((innerSL ℝ b).hasFDerivAt (x := w)).const_mul (2 : ℝ)
  have htot := (hquad.sub hlin).add_const c
  change HasFDerivAt (affineQuadObj A b c) _ w at htot
  refine htot.congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
    affineQuadGrad_apply, smul_sub, inner_sub_left, real_inner_smul_left, smul_eq_mul]
  have hsym : ⟪A v, w⟫_ℝ = ⟪A w, v⟫_ℝ := (hA.apply_clm v w).trans (real_inner_comm (A w) v)
  linarith

/-- Fréchet derivative of `affineQuadObj A b c` for self-adjoint `A : H →L[ℝ] H`. -/
theorem hasFDerivAt_affineQuadObj [CompleteSpace H] {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (b : H) (c : ℝ) (w : H) :
    HasFDerivAt (affineQuadObj A b c) (innerSL ℝ (affineQuadGrad A b w)) w :=
  hasFDerivAt_affineQuadObj_of_isSymmetric
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) b c w

/-- Gradient `HasGradientAt (affineQuadObj A b c) (affineQuadGrad A b w) w` for self-adjoint
`A : H →L[ℝ] H`. -/
theorem hasGradientAt_affineQuadObj [CompleteSpace H] {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (b : H) (c : ℝ) (w : H) :
    HasGradientAt (affineQuadObj A b c) (affineQuadGrad A b w) w :=
  hasGradientAt_iff_hasFDerivAt.2
    (toDual_eq_innerSL (affineQuadGrad A b w) ▸ hasFDerivAt_affineQuadObj hA b c w)

/-- **Convexity of `affineQuadObj A b c`:** whenever `∀ v, 0 ≤ ⟪A v, v⟫_ℝ`,
`affineQuadObj A b c` is convex on `Set.univ` (without requiring completeness or symmetry). -/
theorem convexOn_affineQuadObj {A : H →L[ℝ] H} (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ) (b : H) (c : ℝ) :
    ConvexOn ℝ Set.univ (affineQuadObj A b c) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [affineQuadObj_apply, smul_eq_mul]
  have hdiff : α * ⟪A x, x⟫_ℝ + β * ⟪A y, y⟫_ℝ - ⟪A (α • x + β • y), α • x + β • y⟫_ℝ =
      α * β * ⟪A (x - y), x - y⟫_ℝ := by
    have hβ_eq : β = 1 - α := by linarith
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    subst hβ_eq
    ring
  have hlin : ⟪b, α • x + β • y⟫_ℝ = α * ⟪b, x⟫_ℝ + β * ⟪b, y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hnn : 0 ≤ α * β * ⟪A (x - y), x - y⟫_ℝ :=
    mul_nonneg (mul_nonneg hα hβ) (hpsd (x - y))
  have hc : c = α * c + β * c := by rw [← add_mul, hαβ, one_mul]
  linarith

/-- `(2 * ‖A‖)`-smoothness of `affineQuadObj A b c` with gradient `affineQuadGrad A b` for
symmetric `A` (without completeness). -/
theorem hasLipschitzGrad_affineQuadObj_of_isSymmetric {A : H →L[ℝ] H}
    (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (b : H) (c : ℝ) :
    HasLipschitzGrad (2 * ‖A‖) (affineQuadObj A b c) (affineQuadGrad A b) := by
  refine ⟨mul_nonneg zero_le_two (norm_nonneg A),
    hasFDerivAt_affineQuadObj_of_isSymmetric hA b c, fun x y ↦ ?_⟩
  have hsub : affineQuadGrad A b x - affineQuadGrad A b y = (2 : ℝ) • A (x - y) := by
    rw [affineQuadGrad_apply, affineQuadGrad_apply, ← smul_sub, sub_sub_sub_cancel_right, ← map_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm (x - y)) zero_le_two

/-- **`(2 * ‖A‖)`-smoothness of `affineQuadObj A b c`** with gradient `affineQuadGrad A b` for
self-adjoint `A : H →L[ℝ] H`. -/
theorem hasLipschitzGrad_affineQuadObj [CompleteSpace H] {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (b : H) (c : ℝ) :
    HasLipschitzGrad (2 * ‖A‖) (affineQuadObj A b c) (affineQuadGrad A b) :=
  hasLipschitzGrad_affineQuadObj_of_isSymmetric
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) b c

/-- `(2 * L_A)`-smoothness of `affineQuadObj A b c` whenever `IsSelfAdjoint A` and `‖A‖ ≤ L_A`. -/
theorem hasLipschitzGrad_affineQuadObj_of_norm_le [CompleteSpace H] {A : H →L[ℝ] H} {L_A : ℝ}
    (hA : IsSelfAdjoint A) (hLA : ‖A‖ ≤ L_A) (b : H) (c : ℝ) :
    HasLipschitzGrad (2 * L_A) (affineQuadObj A b c) (affineQuadGrad A b) :=
  (hasLipschitzGrad_affineQuadObj hA b c).mono (by linarith)

/-- **Refined `O(1 / k)` convergence rate for gradient descent on PSD quadratics** (`1 ≤ k`,
`0 < h`, `‖A‖ ≤ L_A`, `h * (2 * L_A) ≤ 1`). -/
theorem affineQuadObj_gradDescentIter_sub_le_sub_div [CompleteSpace H] {A : H →L[ℝ] H} {L_A h : ℝ}
    (hA : IsSelfAdjoint A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ) (hLA : ‖A‖ ≤ L_A)
    (hh : 0 < h) (hhL : h * (2 * L_A) ≤ 1) (b : H) (c : ℝ) (w₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    affineQuadObj A b c (gradDescentIter (affineQuadGrad A b) h w₀ k) - affineQuadObj A b c y ≤
      (‖w₀ - y‖ ^ 2 - ‖gradDescentIter (affineQuadGrad A b) h w₀ k - y‖ ^ 2) /
        (2 * (k : ℝ) * h) :=
  apply_gradDescentIter_sub_le_sub_div_of_hasLipschitzGrad
    (hasLipschitzGrad_affineQuadObj_of_norm_le hA hLA b c)
    (convexOn_affineQuadObj hpsd b c) hh hhL w₀ y hk

/-- **`O(1 / k)` suboptimality bound for gradient descent on PSD quadratics:** for `1 ≤ k`,
`0 < h`, `‖A‖ ≤ L_A`, and `h * (2 * L_A) ≤ 1`,
`affineQuadObj A b c (gradDescentIter (affineQuadGrad A b) h w₀ k) - affineQuadObj A b c y ≤
  ‖w₀ - y‖ ^ 2 / (2 * k * h)`. -/
theorem affineQuadObj_gradDescentIter_sub_le [CompleteSpace H] {A : H →L[ℝ] H} {L_A h : ℝ}
    (hA : IsSelfAdjoint A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ) (hLA : ‖A‖ ≤ L_A)
    (hh : 0 < h) (hhL : h * (2 * L_A) ≤ 1) (b : H) (c : ℝ) (w₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    affineQuadObj A b c (gradDescentIter (affineQuadGrad A b) h w₀ k) - affineQuadObj A b c y ≤
      ‖w₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) :=
  apply_gradDescentIter_sub_le_of_hasLipschitzGrad
    (hasLipschitzGrad_affineQuadObj_of_norm_le hA hLA b c)
    (convexOn_affineQuadObj hpsd b c) hh hhL w₀ y hk

/-- Reciprocal step-size form (`0 < L_A`, `0 < h`, `h ≤ 1 / (2 * L_A)`) of
`affineQuadObj_gradDescentIter_sub_le`. -/
theorem affineQuadObj_gradDescentIter_sub_le_of_le_one_div [CompleteSpace H] {A : H →L[ℝ] H}
    {L_A h : ℝ} (hA : IsSelfAdjoint A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ)
    (hLA_pos : 0 < L_A) (hLA : ‖A‖ ≤ L_A) (hh0 : 0 < h) (hh : h ≤ 1 / (2 * L_A))
    (b : H) (c : ℝ) (w₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    affineQuadObj A b c (gradDescentIter (affineQuadGrad A b) h w₀ k) - affineQuadObj A b c y ≤
      ‖w₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) :=
  apply_gradDescentIter_sub_le_of_le_one_div
    (hasLipschitzGrad_affineQuadObj_of_norm_le hA hLA b c)
    (convexOn_affineQuadObj hpsd b c) (mul_pos two_pos hLA_pos) hh0 hh w₀ y hk

/-- Strict reciprocal step-size form (`0 < L_A`, `0 < h`, `h < 1 / (2 * L_A)`). -/
theorem affineQuadObj_gradDescentIter_sub_le_of_lt_one_div [CompleteSpace H] {A : H →L[ℝ] H}
    {L_A h : ℝ} (hA : IsSelfAdjoint A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ)
    (hLA_pos : 0 < L_A) (hLA : ‖A‖ ≤ L_A) (hh0 : 0 < h) (hh : h < 1 / (2 * L_A))
    (b : H) (c : ℝ) (w₀ y : H) {k : ℕ} (hk : 1 ≤ k) :
    affineQuadObj A b c (gradDescentIter (affineQuadGrad A b) h w₀ k) - affineQuadObj A b c y ≤
      ‖w₀ - y‖ ^ 2 / (2 * (k : ℝ) * h) :=
  affineQuadObj_gradDescentIter_sub_le_of_le_one_div hA hpsd hLA_pos hLA hh0 hh.le b c w₀ y hk

end AffineQuadObjCalculus

section ParametricAffineQuadGradCont

variable {P H : Type*} [TopologicalSpace P] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Joint `ContinuousOn` of `(θ, w) ↦ affineQuadGrad (A θ) (b θ) w` on `S ×ˢ Set.univ`. -/
theorem continuousOn_uncurry_affineQuadGrad {S : Set P} {A : P → (H →L[ℝ] H)} {b : P → H}
    (hA : ContinuousOn A S) (hb : ContinuousOn b S) :
    ContinuousOn (fun p : P × H ↦ affineQuadGrad (A p.1) (b p.1) p.2) (S ×ˢ Set.univ) := by
  simp only [affineQuadGrad_apply]
  have hfst : MapsTo (Prod.fst : P × H → P) (S ×ˢ Set.univ) S := mapsTo_fst_prod
  exact continuousOn_const.smul ((isBoundedBilinearMap_apply.continuous.comp_continuousOn
    ((hA.comp continuousOn_fst hfst).prodMk continuousOn_snd)).sub (hb.comp continuousOn_fst hfst))

/-- **Parametric `ContinuousOn` regularity of finite-horizon quadratic gradient descent.** -/
theorem continuousOn_gradDescentIter_affineQuadGrad {S : Set P} {A : P → (H →L[ℝ] H)}
    {b w₀ : P → H} (hA : ContinuousOn A S) (hb : ContinuousOn b S) (hw₀ : ContinuousOn w₀ S)
    (h : ℝ) (k : ℕ) :
    ContinuousOn (fun θ ↦ gradDescentIter (affineQuadGrad (A θ) (b θ)) h (w₀ θ) k) S :=
  continuousOn_gradDescentIter (continuousOn_uncurry_affineQuadGrad hA hb) hw₀ h k

/-- Global `Continuous` regularity of
`θ ↦ gradDescentIter (affineQuadGrad (A θ) (b θ)) h (w₀ θ) k`. -/
theorem continuous_gradDescentIter_affineQuadGrad {A : P → (H →L[ℝ] H)} {b w₀ : P → H}
    (hA : Continuous A) (hb : Continuous b) (hw₀ : Continuous w₀) (h : ℝ) (k : ℕ) :
    Continuous (fun θ ↦ gradDescentIter (affineQuadGrad (A θ) (b θ)) h (w₀ θ) k) :=
  continuousOn_univ.1
    (continuousOn_gradDescentIter_affineQuadGrad
      hA.continuousOn hb.continuousOn hw₀.continuousOn h k)

end ParametricAffineQuadGradCont

section ParametricAffineQuadGradSmooth

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Joint `DifferentiableOn` of `(θ, w) ↦ affineQuadGrad (A θ) (b θ) w` on `S ×ˢ Set.univ`. -/
theorem differentiableOn_uncurry_affineQuadGrad {S : Set P} {A : P → (H →L[ℝ] H)} {b : P → H}
    (hA : DifferentiableOn ℝ A S) (hb : DifferentiableOn ℝ b S) :
    DifferentiableOn ℝ (fun p : P × H ↦ affineQuadGrad (A p.1) (b p.1) p.2) (S ×ˢ Set.univ) := by
  simp only [affineQuadGrad_apply]
  have hfst : MapsTo (Prod.fst : P × H → P) (S ×ˢ Set.univ) S := mapsTo_fst_prod
  exact (DifferentiableOn.sub (fun p hp ↦ ((hA.comp differentiableOn_fst hfst) p hp).clm_apply
    (differentiableOn_snd p hp)) (hb.comp differentiableOn_fst hfst)).const_smul (2 : ℝ)

/-- **Parametric `DifferentiableOn` regularity of finite-horizon quadratic gradient descent.** -/
theorem differentiableOn_gradDescentIter_affineQuadGrad {S : Set P} {A : P → (H →L[ℝ] H)}
    {b w₀ : P → H} (hA : DifferentiableOn ℝ A S) (hb : DifferentiableOn ℝ b S)
    (hw₀ : DifferentiableOn ℝ w₀ S) (h : ℝ) (k : ℕ) :
    DifferentiableOn ℝ (fun θ ↦ gradDescentIter (affineQuadGrad (A θ) (b θ)) h (w₀ θ) k) S :=
  differentiableOn_gradDescentIter (differentiableOn_uncurry_affineQuadGrad hA hb) hw₀ h k

/-- Global Fréchet differentiability of
`θ ↦ gradDescentIter (affineQuadGrad (A θ) (b θ)) h (w₀ θ) k`. -/
theorem differentiable_gradDescentIter_affineQuadGrad {A : P → (H →L[ℝ] H)} {b w₀ : P → H}
    (hA : Differentiable ℝ A) (hb : Differentiable ℝ b) (hw₀ : Differentiable ℝ w₀)
    (h : ℝ) (k : ℕ) :
    Differentiable ℝ (fun θ ↦ gradDescentIter (affineQuadGrad (A θ) (b θ)) h (w₀ θ) k) :=
  differentiableOn_univ.1 (differentiableOn_gradDescentIter_affineQuadGrad hA.differentiableOn
    hb.differentiableOn hw₀.differentiableOn h k)

/-- Joint `ContDiffOn` of `(θ, w) ↦ affineQuadGrad (A θ) (b θ) w` on `S ×ˢ Set.univ`. -/
theorem contDiffOn_uncurry_affineQuadGrad {n : ℕ∞ω} {S : Set P} {A : P → (H →L[ℝ] H)} {b : P → H}
    (hA : ContDiffOn ℝ n A S) (hb : ContDiffOn ℝ n b S) :
    ContDiffOn ℝ n (fun p : P × H ↦ affineQuadGrad (A p.1) (b p.1) p.2) (S ×ˢ Set.univ) := by
  simp only [affineQuadGrad_apply]
  have hfst : MapsTo (Prod.fst : P × H → P) (S ×ˢ Set.univ) S := mapsTo_fst_prod
  exact contDiffOn_const.smul (((hA.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd).sub
    (hb.comp contDiffOn_fst hfst))

/-- **Parametric `ContDiffOn` regularity of finite-horizon quadratic gradient descent.** -/
theorem contDiffOn_gradDescentIter_affineQuadGrad {n : ℕ∞ω} {S : Set P} {A : P → (H →L[ℝ] H)}
    {b w₀ : P → H} (hA : ContDiffOn ℝ n A S) (hb : ContDiffOn ℝ n b S)
    (hw₀ : ContDiffOn ℝ n w₀ S) (h : ℝ) (k : ℕ) :
    ContDiffOn ℝ n (fun θ ↦ gradDescentIter (affineQuadGrad (A θ) (b θ)) h (w₀ θ) k) S :=
  contDiffOn_gradDescentIter (contDiffOn_uncurry_affineQuadGrad hA hb) hw₀ h k

/-- Global `C^n` smoothness of `θ ↦ gradDescentIter (affineQuadGrad (A θ) (b θ)) h (w₀ θ) k`. -/
theorem contDiff_gradDescentIter_affineQuadGrad {n : ℕ∞ω} {A : P → (H →L[ℝ] H)} {b w₀ : P → H}
    (hA : ContDiff ℝ n A) (hb : ContDiff ℝ n b) (hw₀ : ContDiff ℝ n w₀) (h : ℝ) (k : ℕ) :
    ContDiff ℝ n (fun θ ↦ gradDescentIter (affineQuadGrad (A θ) (b θ)) h (w₀ θ) k) :=
  contDiffOn_univ.1
    (contDiffOn_gradDescentIter_affineQuadGrad hA.contDiffOn hb.contDiffOn hw₀.contDiffOn h k)

end ParametricAffineQuadGradSmooth

section EuclideanMatrixBridge

private lemma toEuclideanLin_toContinuousLinearMap_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    M.toEuclideanLin.toContinuousLinearMap =
      ∑ i : ι, ∑ j : ι,
        M i j • (Matrix.single i j (1 : ℝ)).toEuclideanLin.toContinuousLinearMap := by
  let Φ : Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    LinearMap.toContinuousLinearMap.comp (Matrix.toEuclideanLin : Matrix ι ι ℝ ≃ₗ[ℝ] _).toLinearMap
  change Φ M = ∑ i : ι, ∑ j : ι, M i j • Φ (Matrix.single i j (1 : ℝ))
  have hM : M = ∑ i : ι, ∑ j : ι, M i j • Matrix.single i j (1 : ℝ) := by
    ext i j; simp [Matrix.sum_apply, Matrix.single, ite_and]
  conv_lhs => rw [hM]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ Φ.map_smul (M i j) (Matrix.single i j (1 : ℝ))

private lemma continuousOn_sum_aux {P α E : Type*} [TopologicalSpace P] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] {S : Set P} (s : Finset α) {f : α → P → E}
    (hf : ∀ a ∈ s, ContinuousOn (f a) S) : ContinuousOn (fun θ ↦ ∑ a ∈ s, f a θ) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : P ↦ (0 : E)) S)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Entrywise-to-operator `ContinuousOn` Euclidean matrix bridge.** -/
theorem continuousOn_toEuclideanLin_toContinuousLinearMap {P ι : Type*} [TopologicalSpace P]
    [Fintype ι] [DecidableEq ι] {S : Set P} {G : P → Matrix ι ι ℝ}
    (hG : ∀ i j, ContinuousOn (fun θ ↦ G θ i j) S) :
    ContinuousOn (fun θ ↦ (G θ).toEuclideanLin.toContinuousLinearMap) S := by
  have heq : (fun θ ↦ (G θ).toEuclideanLin.toContinuousLinearMap) = fun θ ↦ ∑ i : ι, ∑ j : ι,
      G θ i j • (Matrix.single i j (1 : ℝ)).toEuclideanLin.toContinuousLinearMap :=
    funext fun θ ↦ toEuclideanLin_toContinuousLinearMap_eq_sum (G θ)
  rw [heq]
  exact continuousOn_sum_aux _ fun i _ ↦
    continuousOn_sum_aux _ fun j _ ↦ (hG i j).smul continuousOn_const

/-- Global `Continuous` Euclidean matrix operator bridge from entrywise continuity. -/
theorem continuous_toEuclideanLin_toContinuousLinearMap {P ι : Type*} [TopologicalSpace P]
    [Fintype ι] [DecidableEq ι] {G : P → Matrix ι ι ℝ}
    (hG : ∀ i j, Continuous (fun θ ↦ G θ i j)) :
    Continuous (fun θ ↦ (G θ).toEuclideanLin.toContinuousLinearMap) :=
  continuousOn_univ.1
    (continuousOn_toEuclideanLin_toContinuousLinearMap fun i j ↦ (hG i j).continuousOn)

private lemma differentiableOn_sum_aux {P α E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set P} (s : Finset α) {f : α → P → E}
    (hf : ∀ a ∈ s, DifferentiableOn ℝ (f a) S) :
    DifferentiableOn ℝ (fun θ ↦ ∑ a ∈ s, f a θ) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Entrywise-to-operator `DifferentiableOn` Euclidean matrix bridge.** -/
theorem differentiableOn_toEuclideanLin_toContinuousLinearMap {P ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] [DecidableEq ι]
    {S : Set P} {G : P → Matrix ι ι ℝ}
    (hG : ∀ i j, DifferentiableOn ℝ (fun θ ↦ G θ i j) S) :
    DifferentiableOn ℝ (fun θ ↦ (G θ).toEuclideanLin.toContinuousLinearMap) S := by
  have heq : (fun θ ↦ (G θ).toEuclideanLin.toContinuousLinearMap) = fun θ ↦ ∑ i : ι, ∑ j : ι,
      G θ i j • (Matrix.single i j (1 : ℝ)).toEuclideanLin.toContinuousLinearMap :=
    funext fun θ ↦ toEuclideanLin_toContinuousLinearMap_eq_sum (G θ)
  rw [heq]
  exact differentiableOn_sum_aux _ fun i _ ↦ differentiableOn_sum_aux _ fun j _ ↦
    (hG i j).smul_const ((Matrix.single i j (1 : ℝ)).toEuclideanLin.toContinuousLinearMap)

/-- Global Fréchet differentiability Euclidean matrix operator bridge. -/
theorem differentiable_toEuclideanLin_toContinuousLinearMap {P ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] [DecidableEq ι] {G : P → Matrix ι ι ℝ}
    (hG : ∀ i j, Differentiable ℝ (fun θ ↦ G θ i j)) :
    Differentiable ℝ (fun θ ↦ (G θ).toEuclideanLin.toContinuousLinearMap) :=
  differentiableOn_univ.1
    (differentiableOn_toEuclideanLin_toContinuousLinearMap fun i j ↦ (hG i j).differentiableOn)

/-- **Entrywise-to-operator `ContDiffOn` Euclidean matrix bridge.** -/
theorem contDiffOn_toEuclideanLin_toContinuousLinearMap {P ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] [DecidableEq ι]
    {n : ℕ∞ω} {S : Set P} {G : P → Matrix ι ι ℝ}
    (hG : ∀ i j, ContDiffOn ℝ n (fun θ ↦ G θ i j) S) :
    ContDiffOn ℝ n (fun θ ↦ (G θ).toEuclideanLin.toContinuousLinearMap) S := by
  have heq : (fun θ ↦ (G θ).toEuclideanLin.toContinuousLinearMap) = fun θ ↦ ∑ i : ι, ∑ j : ι,
      G θ i j • (Matrix.single i j (1 : ℝ)).toEuclideanLin.toContinuousLinearMap :=
    funext fun θ ↦ toEuclideanLin_toContinuousLinearMap_eq_sum (G θ)
  rw [heq]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hG i j).smul contDiffOn_const

/-- Global `C^n` Euclidean matrix operator bridge from entrywise `C^n` smoothness. -/
theorem contDiff_toEuclideanLin_toContinuousLinearMap {P ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] [DecidableEq ι]
    {n : ℕ∞ω} {G : P → Matrix ι ι ℝ} (hG : ∀ i j, ContDiff ℝ n (fun θ ↦ G θ i j)) :
    ContDiff ℝ n (fun θ ↦ (G θ).toEuclideanLin.toContinuousLinearMap) :=
  contDiffOn_univ.1
    (contDiffOn_toEuclideanLin_toContinuousLinearMap fun i j ↦ (hG i j).contDiffOn)

/-- Self-adjointness of `M.toEuclideanLin.toContinuousLinearMap` on `EuclideanSpace ℝ ι` is
equivalent to symmetry `M.IsSymm` of `M : Matrix ι ι ℝ`. -/
theorem isSelfAdjoint_toEuclideanLin_toContinuousLinearMap_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} :
    IsSelfAdjoint M.toEuclideanLin.toContinuousLinearMap ↔ M.IsSymm := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  change M.toEuclideanLin.IsSymmetric ↔ M.IsSymm
  rw [Matrix.isSymmetric_toEuclideanLin_iff, Matrix.IsHermitian, Matrix.IsSymm,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- A positive-semidefinite real matrix `M : Matrix ι ι ℝ` induces a nonnegative quadratic form
`0 ≤ ⟪M.toEuclideanLin.toContinuousLinearMap v, v⟫_ℝ` on `EuclideanSpace ℝ ι`. -/
theorem inner_toEuclideanLin_toContinuousLinearMap_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪M.toEuclideanLin.toContinuousLinearMap v, v⟫_ℝ := by
  have hdot := hM.dotProduct_mulVec_nonneg v.ofLp
  have heq : ⟪M.toEuclideanLin.toContinuousLinearMap v, v⟫_ℝ = star v.ofLp ⬝ᵥ M.mulVec v.ofLp := by
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.inner_apply,
      RCLike.inner_apply, RCLike.conj_to_real, star_trivial, dotProduct]
  rwa [heq]

end EuclideanMatrixBridge

/-! ### Non-vacuity and step-size sharpness witnesses -/

section Witnesses

/-- **Active `[Nontrivial]` non-vacuity witness:** on every nontrivial real inner product space `H`
(without completeness), `f(x) = ‖x‖ ^ 2 / 2` with `g = id` and `h = 1 / 2` achieves strict
movement, strict objective descent, and strict slack in the `O(1 / k)` suboptimality bound. -/
theorem exists_nontrivial_gradDescentIter_sub_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : H → ℝ) (g : H → H) (h : ℝ) (x₀ : H),
      ConvexOn ℝ Set.univ f ∧ HasLipschitzGrad 1 f g ∧ 0 < h ∧ h * 1 ≤ 1 ∧
        gradDescentIter g h x₀ 1 ≠ x₀ ∧
        f (gradDescentIter g h x₀ 1) < f x₀ ∧
        f (gradDescentIter g h x₀ 1) - f 0 < ‖x₀ - 0‖ ^ 2 / (2 * (1 : ℕ) * h) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hf_eq : f = affineQuadObj ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H) 0 0 := by
    ext x; simp [f, real_inner_smul_left]; ring
  have hpos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx₀)
  refine ⟨f, id, 1 / 2, x₀, ?_, hasLipschitzGrad_half_norm_sq, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · rw [hf_eq]
    exact convexOn_affineQuadObj (fun v ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]; positivity) 0 0
  · simp only [gradDescentIter_succ, gradDescentIter_zero, gradDescentStep_apply, id_eq]
    intro heq
    have hsmul : (-(1 / 2 : ℝ)) • x₀ = 0 :=
      (show (-(1 / 2 : ℝ)) • x₀ = (x₀ - (1 / 2 : ℝ) • x₀) - x₀ by module).trans (sub_eq_zero.2 heq)
    exact hx₀ ((smul_eq_zero.1 hsmul).resolve_left (by norm_num))
  · simp only [gradDescentIter_succ, gradDescentIter_zero, gradDescentStep_apply, id_eq, f]
    rw [show x₀ - (1 / 2 : ℝ) • x₀ = (1 / 2 : ℝ) • x₀ by module, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  · simp only [gradDescentIter_succ, gradDescentIter_zero, gradDescentStep_apply, id_eq, f,
      norm_zero, sub_zero, Nat.cast_one]
    rw [show x₀ - (1 / 2 : ℝ) • x₀ = (1 / 2 : ℝ) • x₀ by module, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num at *; linarith

/-- **Sharpness counterexample for the factor `2` in quadratic step sizes:** on `ℝ`, for
`A = ContinuousLinearMap.id ℝ ℝ` (`‖A‖ = 1`), `ψ(w) = affineQuadObj A 0 0 w = w ^ 2` has sharp
gradient Lipschitz constant `2`; taking `h = 9 / 10` (`1 / 2 < h ≤ 1 / ‖A‖`) violates the `O(1 / k)`
bound at `k = 1`, `w₀ = 1`, `y = 0` (`ψ(w₁) = 16 / 25 > 5 / 9`). -/
theorem not_affineQuadObj_gradDescentIter_sub_le_of_half_lt_step :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    IsSelfAdjoint A ∧ (∀ v : ℝ, 0 ≤ ⟪A v, v⟫_ℝ) ∧ ‖A‖ = 1 ∧
      HasLipschitzGrad 2 (affineQuadObj A 0 0) (affineQuadGrad A 0) ∧
      (0 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) ≤ 1 / ‖A‖ ∧
      affineQuadObj A 0 0 (gradDescentIter (affineQuadGrad A 0) (9 / 10) 1 1) = 16 / 25 ∧
      ‖(1 : ℝ) - 0‖ ^ 2 / (2 * (1 : ℕ) * (9 / 10 : ℝ)) = 5 / 9 ∧
      ¬ (affineQuadObj A 0 0 (gradDescentIter (affineQuadGrad A 0) (9 / 10) 1 1) -
          affineQuadObj A 0 0 0 ≤
          ‖(1 : ℝ) - 0‖ ^ 2 / (2 * (1 : ℕ) * (9 / 10 : ℝ))) := by
  dsimp only
  have hA : IsSelfAdjoint (ContinuousLinearMap.id ℝ ℝ) := IsSelfAdjoint.one _
  have hnorm : ‖ContinuousLinearMap.id ℝ ℝ‖ = 1 := ContinuousLinearMap.norm_id
  have hpsd : ∀ v : ℝ, 0 ≤ ⟪ContinuousLinearMap.id ℝ ℝ v, v⟫_ℝ := fun v ↦ by
    simp only [ContinuousLinearMap.id_apply, Real.inner_apply]; exact mul_self_nonneg v
  have hlip : HasLipschitzGrad 2 (affineQuadObj (ContinuousLinearMap.id ℝ ℝ) 0 0)
      (affineQuadGrad (ContinuousLinearMap.id ℝ ℝ) 0) := by
    simpa [hnorm] using hasLipschitzGrad_affineQuadObj hA 0 0
  have hw1 : affineQuadObj (ContinuousLinearMap.id ℝ ℝ) 0 0
      (gradDescentIter (affineQuadGrad (ContinuousLinearMap.id ℝ ℝ) 0) (9 / 10) 1 1) =
      16 / 25 := by
    simp only [gradDescentIter_succ, gradDescentIter_zero, gradDescentStep_apply,
      affineQuadGrad_apply, affineQuadObj_apply, ContinuousLinearMap.id_apply, Real.inner_apply,
      smul_eq_mul]
    norm_num
  have hrhs : ‖(1 : ℝ) - 0‖ ^ 2 / (2 * (1 : ℕ) * (9 / 10 : ℝ)) = 5 / 9 := by norm_num
  refine ⟨hA, hpsd, hnorm, hlip, by norm_num, by rw [hnorm]; norm_num, hw1, hrhs, ?_⟩
  rw [hw1, affineQuadObj_zero, sub_zero, hrhs]; norm_num

end Witnesses

end Optimization

end
