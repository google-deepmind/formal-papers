/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# First-Order Strong Convexity Characterizations and Step-Weighted Gradient Bounds

Coordinate-free first-order characterizations of `μ`-strong convexity, finite-dimensional existence
and uniqueness of stationary global minimizers, step-weighted gradient inner-product lower bounds,
and step-rescaled gradient norm bounds on real inner product spaces `E`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Optimization.strongConvexOn_univ_iff_add_inner_add_half_le`,
  `Optimization.strongConvexOn_univ_iff_mul_norm_sq_le_inner`: global first-order tangent
  paraboloid and strong gradient monotonicity characterizations of `StrongConvexOn univ μ f`.
* `Optimization.existsUnique_isMinOn_of_strongConvexOn_of_finiteDimensional`,
  `Optimization.grad_eq_zero_of_isMinOn`,
  `Optimization.isMinOn_univ_iff_grad_eq_zero_of_convexOn`,
  `Optimization.existsUnique_isMinOn_and_grad_eq_zero_of_strongConvexOn`: first-order Fermat
  stationarity and finite-dimensional existence and uniqueness of global minimizers.
* `Optimization.beiser_grad_inner_lower_bound`, `Optimization.mul_norm_grad_le_tildeL`,
  `Optimization.mul_norm_grad_le_tildeL_of_nontrivial`: step-weighted gradient inner-product lower
  bound `μ / 2 * ‖w - wStar‖ ^ 2 + α / 2 * ‖g w‖ ^ 2 ≤ ⟪g w, w - wStar⟫_ℝ` for `α ≤ 1 / L` and its
  step-rescaled gradient norm corollary `α * ‖g w‖ ≤ (1 + √(1 - α * μ)) * ‖w - wStar‖`.
* `Optimization.beiser_grad_inner_eq_quadratic_real`,
  `Optimization.not_beiser_grad_inner_lower_bound_half_sq_at_three`,
  `Optimization.not_beiser_grad_inner_lower_bound_of_gt_inv`: quadratic exact-equality and
  step-size threshold sharpness checks on `ℝ`.

## References

* Y. Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Springer, 2004,
  Section 2.1, doi:10.1007/978-1-4419-8853-9.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017, doi:10.1137/1.9781611974997.
* Sundar Ganesh, Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk
  using the multi-level Monte Carlo method*, arXiv:2210.03485 (2022) (source licensed under CC
  BY 4.0).

## Tags

strong convexity, smoothness, gradient descent, first-order optimality, inner product space
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. First-order characterizations and global minimizers -/

section FirstOrderStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global tangent paraboloid characterization of `μ`-strong convexity on `Set.univ` for a Fréchet
differentiable potential `f` with Riesz gradient map `g`. -/
theorem strongConvexOn_univ_iff_add_inner_add_half_le {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    StrongConvexOn univ μ f ↔
      ∀ x y : E, f x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  refine ⟨fun hf x y ↦ hf.add_inner_add_half_le_of_hasFDerivAt (hd x) y, fun htan ↦ ?_⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hxz : x - z = b • (x - y) := by
    have hb' : 1 - a = b := by linarith
    calc
      x - (a • x + b • y) = (1 - a) • x - b • y := by module
      _ = b • (x - y) := by rw [hb', smul_sub]
  have hyz : y - z = (-a) • (x - y) := by
    have ha' : 1 - b = a := by linarith
    calc
      y - (a • x + b • y) = -a • x + (1 - b) • y := by module
      _ = (-a) • (x - y) := by rw [ha']; module
  have h1 := htan z x
  have h2 := htan z y
  rw [hxz, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb, mul_pow] at h1
  rw [hyz, real_inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow] at h2
  have hm1 : a * (f z + b * ⟪g z, x - y⟫_ℝ + μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) ≤ a * f x :=
    mul_le_mul_of_nonneg_left h1 ha
  have hm2 : b * (f z + -a * ⟪g z, x - y⟫_ℝ + μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) ≤ b * f y :=
    mul_le_mul_of_nonneg_left h2 hb
  simp only [smul_eq_mul]
  have hcomb : (a + b) * f z + a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) ≤
      a * f x + b * f y := by
    linarith
  rw [hab, one_mul, mul_one] at hcomb
  linarith

/-- Global strong gradient monotonicity characterization of `μ`-strong convexity on `Set.univ`
when `f` has continuous Riesz gradient map `g`. -/
theorem strongConvexOn_univ_iff_mul_norm_sq_le_inner {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (hg : Continuous g) :
    StrongConvexOn univ μ f ↔
      ∀ x y : E, μ * ‖y - x‖ ^ 2 ≤ ⟪g y - g x, y - x⟫_ℝ := by
  -- Step 1: Forward implication from strong convexity and tangent paraboloids.
  refine ⟨fun hf x y ↦ TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hd y x,
    fun hmono ↦ (strongConvexOn_univ_iff_add_inner_add_half_le hd).2 fun x y ↦ ?_⟩
  -- Step 2: Differentiate `t ↦ f (x + t • (y - x))` on `[0, 1]` and apply FTC.
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa only [γ, id_eq, one_smul] using
      (HasDerivAt.smul_const (hasDerivAt_id t) (y - x)).const_add x
  have hφ : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) ⟪g (γ t), y - x⟫_ℝ t := fun t ↦ by
    simpa [Function.comp_def, innerSL_apply_apply] using (hd (γ t)).comp_hasDerivAt t (hγ t)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hψ_cont : Continuous (fun t : ℝ ↦ ⟪g (γ t), y - x⟫_ℝ) :=
    (hg.comp hγ_cont).inner continuous_const
  have hint : ∫ t in (0 : ℝ)..1, ⟪g (γ t), y - x⟫_ℝ = f y - f x := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ t)
      (hψ_cont.intervalIntegrable 0 1)
    simpa [γ] using hftc
  -- Step 3: Integrate the affine minorant `lo t = ⟪g x, y - x⟫ + μ * t * ‖y - x‖ ^ 2` on `[0, 1]`.
  let lo : ℝ → ℝ := fun t ↦ ⟪g x, y - x⟫_ℝ + μ * t * ‖y - x‖ ^ 2
  have hlo_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ s * ⟪g x, y - x⟫_ℝ + μ / 2 * s ^ 2 * ‖y - x‖ ^ 2) (lo t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, y - x⟫_ℝ) ⟪g x, y - x⟫_ℝ t := by
      simpa using HasDerivAt.mul_const (hasDerivAt_id t) ⟪g x, y - x⟫_ℝ
    have h2 : HasDerivAt (fun s : ℝ ↦ μ / 2 * s ^ 2 * ‖y - x‖ ^ 2) (μ * t * ‖y - x‖ ^ 2) t := by
      have hp := (HasDerivAt.const_mul (μ / 2) (hasDerivAt_pow 2 t)).mul_const (‖y - x‖ ^ 2)
      convert hp using 1
      ring
    have hadd : HasDerivAt
        (fun s : ℝ ↦ s * ⟪g x, y - x⟫_ℝ + μ / 2 * s ^ 2 * ‖y - x‖ ^ 2)
        (⟪g x, y - x⟫_ℝ + μ * t * ‖y - x‖ ^ 2) t := h1.add h2
    simpa [lo] using hadd
  have hlo_cont : Continuous lo :=
    continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
  have hlo_int : ∫ t in (0 : ℝ)..1, lo t = ⟪g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hlo_deriv t)
      (hlo_cont.intervalIntegrable 0 1)
    simpa using hftc
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, lo t ≤ ⟪g (γ t), y - x⟫_ℝ := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | htpos
    · simp [lo, γ]
    · have hm := hmono x (γ t)
      have hsub : γ t - x = t • (y - x) := by simp [γ]
      rw [hsub, norm_smul, Real.norm_of_nonneg htpos.le, mul_pow, real_inner_smul_right,
        inner_sub_left] at hm
      have hmul : t * (μ * t * ‖y - x‖ ^ 2) ≤ t * (⟪g (γ t), y - x⟫_ℝ - ⟪g x, y - x⟫_ℝ) := by
        linarith
      have hdiv := le_of_mul_le_mul_left hmul htpos
      dsimp only [lo]
      linarith
  have him := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hlo_cont.intervalIntegrable 0 1) (hψ_cont.intervalIntegrable 0 1) hpt
  rw [hlo_int, hint] at him
  linarith

private lemma exists_linear_lower_bound_of_convexOn_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ univ φ) (hφ_cont : Continuous φ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x : E, φ 0 - a * (‖x‖ + 1) ≤ φ x := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image
    (continuous_abs.comp hφ_cont).continuousOn
  let a : ℝ := B + |φ 0|
  have ha0 : 0 ≤ a := add_nonneg ((abs_nonneg (φ 0)).trans
    (hB (mem_image_of_mem _ (mem_closedBall_self zero_le_one)))) (abs_nonneg (φ 0))
  refine ⟨a, ha0, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · have hxb : |φ x| ≤ B := hB (mem_image_of_mem _ (by simpa [dist_zero_right] using hx))
    linarith [mul_nonneg ha0 (norm_nonneg x), (abs_le.1 hxb).1, le_abs_self (φ 0)]
  · push Not at hx
    have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
    let t : ℝ := ‖x‖⁻¹
    have huK : t • x ∈ closedBall (0 : E) 1 := by
      simp only [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ t), t, inv_mul_cancel₀ hxpos.ne', le_refl]
    have hconv := hφ.2 (mem_univ (0 : E)) (mem_univ x)
      (sub_nonneg.2 (inv_le_one_of_one_le₀ hx.le)) (by positivity : 0 ≤ t) (by ring)
    rw [smul_zero, zero_add] at hconv
    change φ (t • x) ≤ (1 - t) * φ 0 + t * φ x at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hxpos.le
    have hrhs : ‖x‖ * ((1 - t) * φ 0 + t * φ x) = (‖x‖ - 1) * φ 0 + φ x := by
      dsimp [t]; field_simp
    rw [hrhs] at hmul
    have hub : |φ (t • x)| ≤ B := hB (mem_image_of_mem _ huK)
    have h1 : -(B * ‖x‖) ≤ ‖x‖ * φ (t • x) := by nlinarith [(abs_le.1 hub).1]
    have h2 : ‖x‖ * φ 0 ≤ |φ 0| * ‖x‖ := by nlinarith [le_abs_self (φ 0)]
    linarith

/-- On a finite-dimensional real inner product space, every continuous `μ`-strongly convex
potential (`0 < μ`) admits a unique global minimizer on `Set.univ`. -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_finiteDimensional [FiniteDimensional ℝ E]
    {μ : ℝ} {f : E → ℝ} (hμ : 0 < μ) (hf_cont : Continuous f) (hf : StrongConvexOn univ μ f) :
    ∃! wStar : E, IsMinOn f univ wStar := by
  -- Step 1: Extract a linear lower bound on the convex shift `φ x = f x - (μ / 2) * ‖x‖ ^ 2`.
  let φ : E → ℝ := fun x ↦ f x - μ / 2 * ‖x‖ ^ 2
  have hφ : ConvexOn ℝ univ φ := strongConvexOn_iff_convex.1 hf
  have hφ_cont : Continuous φ := hf_cont.sub (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨a, _, hlin⟩ := exists_linear_lower_bound_of_convexOn_of_finiteDimensional hφ hφ_cont
  -- Step 2: Show the sublevel set `S = {x | f x ≤ f 0}` is bounded, closed, hence compact.
  let K0 : ℝ := max (f 0 - φ 0 + a + a ^ 2 / μ) 0
  let R : ℝ := 1 + K0 / (μ / 4)
  let S : Set E := {x : E | f x ≤ f 0}
  have hsub : S ⊆ closedBall (0 : E) R := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx
    rw [mem_closedBall, dist_zero_right]
    have hcomp : a * ‖x‖ ≤ μ / 4 * ‖x‖ ^ 2 + a ^ 2 / μ := by
      have hnn : 0 ≤ μ / 4 * (‖x‖ - 2 * a / μ) ^ 2 := by positivity
      have hsq : μ / 4 * (‖x‖ - 2 * a / μ) ^ 2 = μ / 4 * ‖x‖ ^ 2 - a * ‖x‖ + a ^ 2 / μ := by
        field_simp; ring
      linarith
    have hf_eq : f x = φ x + μ / 2 * ‖x‖ ^ 2 := by simp [φ]
    have hq : μ / 4 * ‖x‖ ^ 2 ≤ K0 :=
      (by linarith [hlin x] : μ / 4 * ‖x‖ ^ 2 ≤ f 0 - φ 0 + a + a ^ 2 / μ).trans (le_max_left _ _)
    have hnorm_sq : ‖x‖ ^ 2 ≤ K0 / (μ / 4) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hnorm_le : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
      rcases le_or_gt ‖x‖ 1 with h1 | h1 <;> [linarith [sq_nonneg ‖x‖]; nlinarith]
    dsimp only [R]; linarith
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_le hf_cont continuous_const) hsub
  -- Step 3: Attain the global minimum on `S` and deduce uniqueness from strict convexity.
  obtain ⟨wStar, _, hwStar_min⟩ := hS_compact.exists_isMinOn
    (show S.Nonempty from ⟨0, show f 0 ≤ f 0 from le_rfl⟩) hf_cont.continuousOn
  have hmin : IsMinOn f univ wStar := fun y _ ↦ by
    by_cases hy : y ∈ S
    · exact hwStar_min hy
    · exact (hwStar_min (show (0 : E) ∈ S from show f 0 ≤ f 0 from le_rfl)).trans
        (lt_of_not_ge hy).le
  refine ⟨wStar, hmin, fun y hymin ↦ ?_⟩
  by_contra hne
  have hstrict := (hf.strictConvexOn hμ).2 (mem_univ wStar) (mem_univ y) (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : f wStar ≤ f ((1 / 2 : ℝ) • wStar + (1 / 2 : ℝ) • y) := hmin (mem_univ _)
  have heq : f wStar = f y := le_antisymm (hmin (mem_univ y)) (hymin (mem_univ wStar))
  simp only [smul_eq_mul] at hstrict
  linarith

/-- First-order Fermat stationarity: if `f` has Fréchet derivative `innerSL ℝ (g wStar)` at a
global minimizer `wStar` on `Set.univ`, then `g wStar = 0`. -/
theorem grad_eq_zero_of_isMinOn {f : E → ℝ} {g : E → E} {wStar : E}
    (hd : HasFDerivAt f (innerSL ℝ (g wStar)) wStar) (hmin : IsMinOn f univ wStar) :
    g wStar = 0 := by
  have hloc : IsLocalMin f wStar := Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have hf0 : innerSL ℝ (g wStar) = 0 := IsLocalMin.hasFDerivAt_eq_zero hloc hd
  have hsq : ‖g wStar‖ ^ 2 = 0 := by
    have h0 := DFunLike.congr_fun hf0 (g wStar)
    simpa [real_inner_self_eq_norm_sq] using h0
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- For a convex function `f` on `Set.univ` that is Fréchet differentiable at `wStar` with Riesz
gradient `gw`, `wStar` is a global minimizer of `f` on `Set.univ` if and only if `gw = 0`. -/
theorem isMinOn_univ_iff_grad_eq_zero_of_convexOn {f : E → ℝ} {wStar gw : E}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ gw) wStar) :
    IsMinOn f univ wStar ↔ gw = 0 := by
  refine ⟨fun hmin ↦ grad_eq_zero_of_isMinOn (g := fun _ ↦ gw) hd hmin, fun hgw y _ ↦ ?_⟩
  have hsupp := hf.add_inner_le_of_hasFDerivAt (g := fun _ ↦ gw) hd y
  simpa [hgw] using hsupp

/-- Finite-dimensional existence and uniqueness of the stationary global minimizer for a
Fréchet differentiable `μ`-strongly convex potential (`0 < μ`). -/
theorem existsUnique_isMinOn_and_grad_eq_zero_of_strongConvexOn [FiniteDimensional ℝ E]
    {μ : ℝ} {f : E → ℝ} {g : E → E} (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    ∃! wStar : E, IsMinOn f univ wStar ∧ g wStar = 0 := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  obtain ⟨wStar, hmin, huniq⟩ :=
    existsUnique_isMinOn_of_strongConvexOn_of_finiteDimensional hμ hf_cont hf
  refine ⟨wStar, ⟨hmin, grad_eq_zero_of_isMinOn (hd wStar) hmin⟩, fun y hy ↦ huniq y hy.1⟩

end FirstOrderStrongConvex

/-! ### 2. Step-weighted gradient inner-product lower bound and norm bound -/

section StepWeightedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Step-weighted gradient inner-product lower bound:** for a `μ`-strongly convex and `L`-smooth
potential `f` (`0 < L`) with gradient map `g`, global minimizer `wStar` on `Set.univ`, and step
size `α ≤ 1 / L`,
`μ / 2 * ‖w - wStar‖ ^ 2 + α / 2 * ‖g w‖ ^ 2 ≤ ⟪g w, w - wStar⟫_ℝ` for all `w : E`. -/
theorem beiser_grad_inner_lower_bound {μ L α : ℝ} {f : E → ℝ} {g : E → E} {wStar : E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hL : 0 < L) (hα : α ≤ 1 / L) (hmin : IsMinOn f univ wStar) (w : E) :
    μ / 2 * ‖w - wStar‖ ^ 2 + α / 2 * ‖g w‖ ^ 2 ≤ ⟪g w, w - wStar⟫_ℝ := by
  have htan := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt w) wStar
  rw [show wStar - w = -(w - wStar) by abel, inner_neg_right, norm_neg] at htan
  have hself := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin w
  have h2L : 0 < 2 * L := by positivity
  have hdiv : 1 / (2 * L) * ‖g w‖ ^ 2 ≤ f w - f wStar := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ h2L]
    linarith
  have halpha : α / 2 * ‖g w‖ ^ 2 ≤ 1 / (2 * L) * ‖g w‖ ^ 2 := by
    have hcoeff : α / 2 ≤ 1 / (2 * L) := by
      have hhalf : α / 2 ≤ (1 / L) / 2 := by linarith
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hhalf
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖g w‖)
  linarith

/-- **Step-rescaled gradient norm bound:** under the hypotheses of `beiser_grad_inner_lower_bound`
together with `0 ≤ α` and `α * μ ≤ 1`,
`α * ‖g w‖ ≤ (1 + Real.sqrt (1 - α * μ)) * ‖w - wStar‖` for all `w : E`. -/
theorem mul_norm_grad_le_tildeL {μ L α : ℝ} {f : E → ℝ} {g : E → E} {wStar : E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hL : 0 < L) (hα0 : 0 ≤ α) (hα : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hmin : IsMinOn f univ wStar) (w : E) :
    α * ‖g w‖ ≤ (1 + Real.sqrt (1 - α * μ)) * ‖w - wStar‖ := by
  have hbeiser := beiser_grad_inner_lower_bound hf hsmooth hL hα hmin w
  have hcs : ⟪g w, w - wStar⟫_ℝ ≤ ‖g w‖ * ‖w - wStar‖ := real_inner_le_norm (g w) (w - wStar)
  have hmul : (2 * α) * (μ / 2 * ‖w - wStar‖ ^ 2 + α / 2 * ‖g w‖ ^ 2) ≤
      (2 * α) * (‖g w‖ * ‖w - wStar‖) :=
    mul_le_mul_of_nonneg_left (hbeiser.trans hcs) (by linarith)
  have hsq : (α * ‖g w‖ - ‖w - wStar‖) ^ 2 ≤ (1 - α * μ) * ‖w - wStar‖ ^ 2 := by
    linarith
  have hrad : (α * ‖g w‖ - ‖w - wStar‖) ^ 2 ≤ (Real.sqrt (1 - α * μ) * ‖w - wStar‖) ^ 2 := by
    simpa [mul_pow, Real.sq_sqrt (sub_nonneg.2 hαμ)] using hsq
  have hdiff : α * ‖g w‖ - ‖w - wStar‖ ≤ Real.sqrt (1 - α * μ) * ‖w - wStar‖ :=
    (abs_le_of_sq_le_sq' hrad (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
  linarith

/-- On any nontrivial real inner product space, `μ ≤ L` holds automatically, so `0 ≤ α` and
`α ≤ 1 / L` imply `α * μ ≤ 1` and yield the step-rescaled gradient bound without an extra
`α * μ ≤ 1` hypothesis. -/
theorem mul_norm_grad_le_tildeL_of_nontrivial [Nontrivial E] {μ L α : ℝ} {f : E → ℝ} {g : E → E}
    {wStar : E} (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hL : 0 < L) (hα0 : 0 ≤ α) (hα : α ≤ 1 / L) (hmin : IsMinOn f univ wStar) (w : E) :
    α * ‖g w‖ ≤ (1 + Real.sqrt (1 - α * μ)) * ‖w - wStar‖ := by
  have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
  have hαμ : α * μ ≤ 1 := by
    have h1 : α * μ ≤ α * L := mul_le_mul_of_nonneg_left hμL hα0
    have h2 : α * L ≤ 1 := (le_div_iff₀ hL).1 hα
    exact h1.trans h2
  exact mul_norm_grad_le_tildeL hf hsmooth hL hα0 hα hαμ hmin w

end StepWeightedGradient

/-! ### 3. Quadratic positive and sharpness witnesses on `ℝ` -/

section Witnesses

private lemma quad_real_props {c : ℝ} (hc : 0 ≤ c) :
    StrongConvexOn univ c (fun x : ℝ ↦ c / 2 * x ^ 2) ∧
      TauCeti.HasLipschitzGrad c (fun x : ℝ ↦ c / 2 * x ^ 2) (fun x : ℝ ↦ c * x) ∧
      IsMinOn (fun x : ℝ ↦ c / 2 * x ^ 2) univ (0 : ℝ) := by
  have hf_eq : (fun x : ℝ ↦ c / 2 * x ^ 2) = fun x : ℝ ↦ c * (‖x‖ ^ 2 / 2) := by
    ext x
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hf_sc_eq : (fun x : ℝ ↦ c / 2 * x ^ 2) = fun x : ℝ ↦ c / 2 * ‖x‖ ^ 2 := by
    ext x
    simp only [Real.norm_eq_abs, sq_abs]
  have hsc : StrongConvexOn univ c (fun x : ℝ ↦ c / 2 * x ^ 2) :=
    hf_sc_eq ▸ TauCeti.strongConvexOn_half_mul_norm_sq c
  have hbase : TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) id :=
    TauCeti.hasLipschitzGrad_half_norm_sq
  have hsmooth : TauCeti.HasLipschitzGrad c (fun x : ℝ ↦ c / 2 * x ^ 2) (fun x : ℝ ↦ c * x) := by
    rw [hf_eq]
    refine ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd := (hbase.hasFDerivAt x).const_mul c
      refine hd.congr_fderiv ?_
      ext
      simp only [smul_apply, innerSL_apply_apply, id_eq, Real.inner_apply, smul_eq_mul]
      ring
    · rw [← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
  have hmin : IsMinOn (fun x : ℝ ↦ c / 2 * x ^ 2) univ (0 : ℝ) := fun x _ ↦
    show c / 2 * (0 : ℝ) ^ 2 ≤ c / 2 * x ^ 2 from by
      have h0 : c / 2 * (0 : ℝ) ^ 2 = 0 := by ring
      rw [h0]
      positivity
  exact ⟨hsc, hsmooth, hmin⟩

/-- **Quadratic exact-equality witness on `ℝ`:** for every `μ > 0`, the potential
`f(x) = (μ / 2) * x ^ 2` with gradient `g(x) = μ * x` is `μ`-strongly convex and `μ`-smooth with
global minimizer `0`, and at step size `α = 1 / μ` attains exact equality simultaneously in both
`beiser_grad_inner_lower_bound` and `mul_norm_grad_le_tildeL` for all `x : ℝ` (with strictly
positive inner product at `x = 1`). -/
theorem beiser_grad_inner_eq_quadratic_real {μ : ℝ} (hμ : 0 < μ) :
    StrongConvexOn univ μ (fun x : ℝ ↦ μ / 2 * x ^ 2) ∧
      TauCeti.HasLipschitzGrad μ (fun x : ℝ ↦ μ / 2 * x ^ 2) (fun x : ℝ ↦ μ * x) ∧
      IsMinOn (fun x : ℝ ↦ μ / 2 * x ^ 2) univ (0 : ℝ) ∧
      0 < ⟪μ * (1 : ℝ), (1 : ℝ) - 0⟫_ℝ ∧
      (∀ x : ℝ,
        μ / 2 * ‖x - (0 : ℝ)‖ ^ 2 + (1 / μ) / 2 * ‖μ * x‖ ^ 2 = ⟪μ * x, x - (0 : ℝ)⟫_ℝ) ∧
      ∀ x : ℝ,
        (1 / μ) * ‖μ * x‖ = (1 + Real.sqrt (1 - (1 / μ) * μ)) * ‖x - (0 : ℝ)‖ := by
  obtain ⟨hsc, hsmooth, hmin⟩ := quad_real_props hμ.le
  refine ⟨hsc, hsmooth, hmin, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [sub_zero, mul_one, Real.inner_apply]
    exact hμ
  · have hμ0 : μ ≠ 0 := hμ.ne'
    simp only [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hμ, mul_pow, sq_abs,
      Real.inner_apply]
    field_simp
    ring
  · have hμ0 : μ ≠ 0 := hμ.ne'
    rw [one_div_mul_cancel hμ0, sub_self, Real.sqrt_zero, add_zero, one_mul, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hμ]
    field_simp

/-- **Concrete step-size sharpness counterexample on `ℝ` at `α = 3 > 2 / L`:** for
`f(x) = (1 / 2) * x ^ 2` with gradient `id` (`μ = L = 1`, `wStar = 0`), step size `α = 3` and
iterate `x = 1` give `1 / 2 * ‖1 - 0‖ ^ 2 + 3 / 2 * ‖g 1‖ ^ 2 = 2 > 1 = ⟪g 1, 1 - 0⟫_ℝ`,
refuting `beiser_grad_inner_lower_bound`. -/
theorem not_beiser_grad_inner_lower_bound_half_sq_at_three :
    StrongConvexOn univ (1 : ℝ) (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) id ∧
      IsMinOn (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) univ (0 : ℝ) ∧
      (2 : ℝ) / 1 < 3 ∧
      (1 : ℝ) / 2 * ‖(1 : ℝ) - 0‖ ^ 2 + (3 : ℝ) / 2 * ‖(id : ℝ → ℝ) 1‖ ^ 2 = 2 ∧
      ⟪(id : ℝ → ℝ) 1, (1 : ℝ) - 0⟫_ℝ = 1 ∧
      ¬ ((1 : ℝ) / 2 * ‖(1 : ℝ) - 0‖ ^ 2 + (3 : ℝ) / 2 * ‖(id : ℝ → ℝ) 1‖ ^ 2 ≤
          ⟪(id : ℝ → ℝ) 1, (1 : ℝ) - 0⟫_ℝ) := by
  obtain ⟨hsc, hsmooth, hmin⟩ := quad_real_props zero_le_one
  have hid : (fun x : ℝ ↦ (1 : ℝ) * x) = id := by
    ext x
    simp
  rw [hid] at hsmooth
  refine ⟨hsc, hsmooth, hmin, by norm_num, ?_, ?_, ?_⟩
  · simp only [sub_zero, id_eq, Real.norm_eq_abs, abs_one]
    norm_num
  · simp
  · simp only [sub_zero, id_eq, Real.norm_eq_abs, abs_one, Real.inner_apply]
    norm_num

/-- **Exact step-size threshold sharpness on `ℝ`:** for every `L > 0` and every `α > 1 / L`, the
`L`-strongly convex, `L`-smooth quadratic `f(x) = (L / 2) * x ^ 2` with gradient `g(x) = L * x` and
minimizer `0` violates `beiser_grad_inner_lower_bound` at `x = 1`, proving that the hypothesis
`α ≤ 1 / L` cannot be relaxed. -/
theorem not_beiser_grad_inner_lower_bound_of_gt_inv {L α : ℝ} (hL : 0 < L) (hα : 1 / L < α) :
    StrongConvexOn univ L (fun x : ℝ ↦ L / 2 * x ^ 2) ∧
      TauCeti.HasLipschitzGrad L (fun x : ℝ ↦ L / 2 * x ^ 2) (fun x : ℝ ↦ L * x) ∧
      IsMinOn (fun x : ℝ ↦ L / 2 * x ^ 2) univ (0 : ℝ) ∧
      ¬ (L / 2 * ‖(1 : ℝ) - 0‖ ^ 2 + α / 2 * ‖L * (1 : ℝ)‖ ^ 2 ≤
          ⟪L * (1 : ℝ), (1 : ℝ) - 0⟫_ℝ) := by
  obtain ⟨hsc, hsmooth, hmin⟩ := quad_real_props hL.le
  refine ⟨hsc, hsmooth, hmin, ?_⟩
  simp only [sub_zero, mul_one, Real.norm_eq_abs, abs_one, one_pow, abs_of_pos hL,
    Real.inner_apply, not_le]
  have h1 : 1 < α * L := (div_lt_iff₀ hL).1 hα
  nlinarith

end Witnesses

end Optimization

end
