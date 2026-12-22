/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DriftSecondOrder.Kernel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Whole-Line Elliptic Maximum Principle and Piecewise-`C²` Resolvent Comparison

This module develops under standard Lean axioms the whole-line maximum and comparison
principles for the linear second-order drift-reaction operator
$$(\mathcal{L}_{v, \alpha} u)(x) = -u''(x) - v u'(x) + \alpha u(x)
\qquad (v \in \mathbb{R}, \; \alpha > 0)$$
and applies them to compare subsolutions and supersolutions against `ODE.driftResolvent` and
`ODE.driftResolventBCF`.

## Main declarations

* **Elliptic operator and growth barrier**: `ODE.driftEllipticOp`, linearity lemmas,
  `ODE.driftEllipticOp_driftResolventBCF`, `ODE.driftBarrier`, `ODE.two_le_driftBarrier`,
  `ODE.driftEllipticOp_driftBarrier_ge`.
* **Whole-line maximum principles**: `ODE.nonpos_of_bddAbove_of_sup_subsolution` (pointwise
  supremum/supporting-subsolution version), `ODE.nonpos_of_bddAbove_of_driftEllipticOp_nonpos`
  (smooth `C²` version), `ODE.nonpos_of_piecewise_strict_corner` (closed corner set with strict
  jumps `dL < dR`), and `ODE.nonpos_of_piecewise_driftEllipticOp_nonpos` (finite corner set
  allowing non-strict jumps `dL ≤ dR`).
* **Resolvent comparison and uniqueness**: `ODE.le_driftResolventBCF_of_subsolution`,
  `ODE.driftResolventBCF_le_of_supersolution`, `ODE.le_driftResolventBCF_of_piecewise`,
  `ODE.driftResolventBCF_le_of_piecewise`, `ODE.eq_driftResolventBCF_of_ode`,
  `ODE.le_of_driftEllipticOp_le`, `ODE.eq_of_driftEllipticOp_eq`.
* **Concrete witnesses and sharpness counterexamples**: `ODE.driftRoots_witness`,
  `ODE.piecewise_subsolution_witness`, `ODE.piecewise_supersolution_witness`,
  `ODE.driftEllipticOp_zero_alpha_counterexample`,
  `ODE.piecewise_reversed_corner_counterexample`.

## References

* Léna Kläy, Léo Girardin, Vincent Calvez, Florence Débarre, *Pulled, pushed or failed: the
  demographic impact of a gene drive can change the nature of its spatial spread*,
  arXiv:2210.13935 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace ODE

/-! ### 1. Elliptic Differential Operator `driftEllipticOp` -/

section EllipticOperator

/-- Linear second-order drift-reaction differential operator
`driftEllipticOp v α u x = -u''(x) - v * u'(x) + α * u(x)`. -/
@[expose]
def driftEllipticOp (v α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv u) x - v * deriv u x + α * u x

theorem driftEllipticOp_def (v α : ℝ) (u : ℝ → ℝ) :
    driftEllipticOp v α u = fun x ↦ -deriv (deriv u) x - v * deriv u x + α * u x := rfl

@[simp, grind =]
theorem driftEllipticOp_apply (v α : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    driftEllipticOp v α u x = -deriv (deriv u) x - v * deriv u x + α * u x := rfl

theorem driftEllipticOp_zero (v α x : ℝ) : driftEllipticOp v α 0 x = 0 := by
  simp [driftEllipticOp_apply]

theorem driftEllipticOp_const (v α c x : ℝ) :
    driftEllipticOp v α (fun _ ↦ c) x = α * c := by
  simp [driftEllipticOp_apply]

/-- Scaling homogeneity of `ODE.driftEllipticOp`. -/
theorem driftEllipticOp_const_mul (v α c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    driftEllipticOp v α (fun y ↦ c * u y) x = c * driftEllipticOp v α u x := by
  simp only [driftEllipticOp_apply]
  have hd1 : deriv (fun y ↦ c * u y) = fun y ↦ c * deriv u y := deriv_const_mul_field' c
  rw [hd1, deriv_const_mul_field' c]
  ring

theorem driftEllipticOp_smul (v α c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    driftEllipticOp v α (c • u) x = c * driftEllipticOp v α u x :=
  driftEllipticOp_const_mul v α c u x

theorem driftEllipticOp_neg (v α : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    driftEllipticOp v α (-u) x = -driftEllipticOp v α u x := by
  simpa using driftEllipticOp_const_mul v α (-1) u x

/-- Additivity of `ODE.driftEllipticOp` where `u₁, u₂` are locally differentiable and
`deriv u₁, deriv u₂` are differentiable at `x`. -/
theorem driftEllipticOp_add {v α : ℝ} {u₁ u₂ : ℝ → ℝ} {x : ℝ}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u₁ y ∧ DifferentiableAt ℝ u₂ y)
    (hd₁ : DifferentiableAt ℝ (deriv u₁) x) (hd₂ : DifferentiableAt ℝ (deriv u₂) x) :
    driftEllipticOp v α (u₁ + u₂) x =
      driftEllipticOp v α u₁ x + driftEllipticOp v α u₂ x := by
  have hdeq : deriv (u₁ + u₂) =ᶠ[𝓝 x] deriv u₁ + deriv u₂ := by
    filter_upwards [hdiff] with y hy
    exact deriv_add hy.1 hy.2
  have h1 : deriv (u₁ + u₂) x = deriv u₁ x + deriv u₂ x := hdeq.eq_of_nhds
  have h2 : deriv (deriv (u₁ + u₂)) x = deriv (deriv u₁) x + deriv (deriv u₂) x :=
    hdeq.deriv_eq.trans (deriv_add hd₁ hd₂)
  simp only [driftEllipticOp_apply, Pi.add_apply, h1, h2]
  ring

/-- Subtractivity of `ODE.driftEllipticOp` where `u₁, u₂` are locally differentiable and
`deriv u₁, deriv u₂` are differentiable at `x`. -/
theorem driftEllipticOp_sub {v α : ℝ} {u₁ u₂ : ℝ → ℝ} {x : ℝ}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u₁ y ∧ DifferentiableAt ℝ u₂ y)
    (hd₁ : DifferentiableAt ℝ (deriv u₁) x) (hd₂ : DifferentiableAt ℝ (deriv u₂) x) :
    driftEllipticOp v α (u₁ - u₂) x =
      driftEllipticOp v α u₁ x - driftEllipticOp v α u₂ x := by
  have hdeq : deriv (u₁ - u₂) =ᶠ[𝓝 x] deriv u₁ - deriv u₂ := by
    filter_upwards [hdiff] with y hy
    exact deriv_sub hy.1 hy.2
  have h1 : deriv (u₁ - u₂) x = deriv u₁ x - deriv u₂ x := hdeq.eq_of_nhds
  have h2 : deriv (deriv (u₁ - u₂)) x = deriv (deriv u₁) x - deriv (deriv u₂) x :=
    hdeq.deriv_eq.trans (deriv_sub hd₁ hd₂)
  simp only [driftEllipticOp_apply, Pi.sub_apply, h1, h2]
  ring

/-- `ODE.driftResolvent` is a right inverse of `ODE.driftEllipticOp`. -/
theorem driftEllipticOp_driftResolvent_of_abs_le_exp {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hc : Continuous h)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    driftEllipticOp v α (driftResolvent v α h) x = h x :=
  ode_driftResolvent_of_abs_le_exp hα hμ hc hbdd x

theorem driftEllipticOp_driftResolventBCF (v α : ℝ) (hα : 0 < α) (h : ℝ →ᵇ ℝ) (x : ℝ) :
    driftEllipticOp v α (driftResolventBCF v α hα h) x = h x :=
  ode_driftResolventBCF v α hα h x

end EllipticOperator

/-! ### 2. Exponential Growth Barrier `driftBarrier` -/

section Barrier

/-- Symmetric exponential growth barrier `ψ_μ(x) = exp (μ * x) + exp (-μ * x)` on `ℝ`. -/
@[expose]
def driftBarrier (μ x : ℝ) : ℝ := Real.exp (μ * x) + Real.exp (-μ * x)

theorem driftBarrier_def (μ : ℝ) :
    driftBarrier μ = fun x ↦ Real.exp (μ * x) + Real.exp (-μ * x) := rfl

@[simp, grind =]
theorem driftBarrier_apply (μ x : ℝ) :
    driftBarrier μ x = Real.exp (μ * x) + Real.exp (-μ * x) := rfl

/-- Uniform lower bound `2 ≤ driftBarrier μ x` for all `μ, x : ℝ`. -/
theorem two_le_driftBarrier (μ x : ℝ) : 2 ≤ driftBarrier μ x := by
  rw [driftBarrier_apply]
  have hsq : 0 ≤ Real.exp (-μ * x) * (Real.exp (μ * x) - 1) ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hid : Real.exp (-μ * x) * (Real.exp (μ * x) - 1) ^ 2 =
      Real.exp (μ * x) - 2 + Real.exp (-μ * x) := by
    have hmul : Real.exp (-μ * x) * Real.exp (μ * x) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc
      Real.exp (-μ * x) * (Real.exp (μ * x) - 1) ^ 2
          = (Real.exp (-μ * x) * Real.exp (μ * x)) * Real.exp (μ * x) -
              2 * (Real.exp (-μ * x) * Real.exp (μ * x)) + Real.exp (-μ * x) := by ring
      _ = Real.exp (μ * x) - 2 + Real.exp (-μ * x) := by rw [hmul, one_mul, mul_one]
  linarith

/-- Strict positivity of `ODE.driftBarrier`. -/
theorem driftBarrier_pos (μ x : ℝ) : 0 < driftBarrier μ x :=
  lt_of_lt_of_le zero_lt_two (two_le_driftBarrier μ x)

/-- Smoothness (`C^∞`) of `ODE.driftBarrier μ`. -/
theorem contDiff_driftBarrier (μ : ℝ) : ContDiff ℝ ⊤ (driftBarrier μ) := by
  rw [driftBarrier_def]
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Continuity of `ODE.driftBarrier μ`. -/
theorem continuous_driftBarrier (μ : ℝ) : Continuous (driftBarrier μ) :=
  (contDiff_driftBarrier μ).continuous

/-- Differentiability of `ODE.driftBarrier μ`. -/
theorem differentiable_driftBarrier (μ : ℝ) : Differentiable ℝ (driftBarrier μ) :=
  (contDiff_driftBarrier μ).differentiable (by simp)

/-- First derivative of `ODE.driftBarrier μ`. -/
theorem deriv_driftBarrier (μ x : ℝ) :
    deriv (driftBarrier μ) x = μ * Real.exp (μ * x) - μ * Real.exp (-μ * x) := by
  have hd1 : HasDerivAt (fun y ↦ Real.exp (μ * y)) (μ * Real.exp (μ * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul μ).exp
  have hd2 : HasDerivAt (fun y ↦ Real.exp (-μ * y)) (-μ * Real.exp (-μ * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-μ)).exp
  rw [driftBarrier_def, sub_eq_add_neg, (hd1.fun_add hd2).deriv]
  ring

/-- Second derivative of `ODE.driftBarrier μ`. -/
theorem deriv_deriv_driftBarrier (μ x : ℝ) :
    deriv (deriv (driftBarrier μ)) x = μ ^ 2 * driftBarrier μ x := by
  have hfn : deriv (driftBarrier μ) = fun y ↦ μ * Real.exp (μ * y) - μ * Real.exp (-μ * y) :=
    funext (deriv_driftBarrier μ)
  rw [hfn]
  have hd1 : HasDerivAt (fun y ↦ μ * Real.exp (μ * y)) (μ * (μ * Real.exp (μ * x))) x :=
    ((hasDerivAt_id x).const_mul μ).exp.congr_deriv (by simp [mul_comm]) |>.const_mul μ
  have hd2 : HasDerivAt (fun y ↦ μ * Real.exp (-μ * y)) (μ * (-μ * Real.exp (-μ * x))) x :=
    ((hasDerivAt_id x).const_mul (-μ)).exp.congr_deriv (by simp [mul_comm]) |>.const_mul μ
  rw [(hd1.fun_sub hd2).deriv, driftBarrier_apply]
  ring

/-- Action of `ODE.driftEllipticOp` on `ODE.driftBarrier μ`. -/
theorem driftEllipticOp_driftBarrier (v α μ x : ℝ) :
    driftEllipticOp v α (driftBarrier μ) x =
      (-μ ^ 2 - v * μ + α) * Real.exp (μ * x) + (-μ ^ 2 + v * μ + α) * Real.exp (-μ * x) := by
  rw [driftEllipticOp_apply, deriv_deriv_driftBarrier, deriv_driftBarrier, driftBarrier_apply]
  ring

/-- Coercive positivity of `driftEllipticOp v α (driftBarrier μ)` for subcritical
`0 ≤ μ < driftDecayRate v α` when `0 < α`. -/
theorem driftEllipticOp_driftBarrier_ge {v α μ : ℝ} (hα : 0 < α) (hμ0 : 0 ≤ μ)
    (hμ : μ < driftDecayRate v α) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : ℝ, c₀ * driftBarrier μ x ≤ driftEllipticOp v α (driftBarrier μ) x := by
  have h1 : 0 < -μ ^ 2 - v * μ + α := by
    have hfac : -μ ^ 2 - v * μ + α = (μ - driftRootNeg v α) * (driftRootPos v α - μ) := by
      have hsum := driftRootPos_add_driftRootNeg v α
      have hprod := driftRootPos_mul_driftRootNeg (v := v) hα.le
      nlinarith
    rw [hfac]
    exact mul_pos (sub_pos.mpr (lt_of_lt_of_le (driftRootNeg_neg hα) hμ0))
      (sub_pos.mpr (lt_of_lt_of_le hμ (driftDecayRate_le_driftRootPos v α)))
  have h2 : 0 < -μ ^ 2 + v * μ + α := by
    have hfac : -μ ^ 2 + v * μ + α = (-driftRootNeg v α - μ) * (driftRootPos v α + μ) := by
      have hsum := driftRootPos_add_driftRootNeg v α
      have hprod := driftRootPos_mul_driftRootNeg (v := v) hα.le
      nlinarith
    rw [hfac]
    exact mul_pos (sub_pos.mpr (lt_of_lt_of_le hμ (driftDecayRate_le_neg_driftRootNeg v α)))
      (add_pos_of_pos_of_nonneg (driftRootPos_pos hα) hμ0)
  refine ⟨min (-μ ^ 2 - v * μ + α) (-μ ^ 2 + v * μ + α), lt_min h1 h2, fun x ↦ ?_⟩
  rw [driftEllipticOp_driftBarrier, driftBarrier_apply, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)

/-- Growth at `±∞`: `driftBarrier μ x → +∞` along `cocompact ℝ` when `0 < μ`. -/
theorem tendsto_driftBarrier_cocompact {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (driftBarrier μ) (cocompact ℝ) atTop := by
  have hle : ∀ x : ℝ, Real.exp (μ * |x|) ≤ driftBarrier μ x := fun x ↦ by
    rw [driftBarrier_apply]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hnorm : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun x ↦ Real.norm_eq_abs x
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (μ * |x|)) (cocompact ℝ) atTop :=
    Real.tendsto_exp_atTop.comp (hnorm.const_mul_atTop hμ)
  exact tendsto_atTop_mono hle hexp

end Barrier

/-! ### 3. Whole-Line Maximum Principles -/

section MaximumPrinciple

private lemma exists_globalMax_sub_mul_driftBarrier {w : ℝ → ℝ} (hw : Continuous w)
    (hbdd : BddAbove (Set.range w)) {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, w x - ε * driftBarrier μ x ≤ w x₀ - ε * driftBarrier μ x₀ := by
  obtain ⟨M, hM⟩ := hbdd
  have hMw : ∀ x : ℝ, w x ≤ M := fun x ↦ hM ⟨x, rfl⟩
  let g : ℝ → ℝ := fun x ↦ w x - ε * driftBarrier μ x
  have hg_cont : Continuous g := hw.sub (continuous_const.mul (continuous_driftBarrier μ))
  have hlim : Tendsto (fun x : ℝ ↦ ε * driftBarrier μ x) (cocompact ℝ) atTop :=
    (tendsto_driftBarrier_cocompact hμ).const_mul_atTop hε
  have hev : ∀ᶠ x : ℝ in cocompact ℝ, M - g 0 < ε * driftBarrier μ x :=
    hlim.eventually (eventually_gt_atTop (M - g 0))
  change {x : ℝ | M - g 0 < ε * driftBarrier μ x} ∈ cocompact ℝ at hev
  rw [Filter.mem_cocompact] at hev
  obtain ⟨K, hK, hKgt⟩ := hev
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max r 0 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have houtside : ∀ x : ℝ, x ∉ Icc (-R) R → g x < g 0 := fun x hx ↦ by
    have hxK : x ∉ K := by
      intro hmem
      have hxb := hr hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxb
      have hxabs : |x| ≤ R := by
        dsimp only [R]
        linarith [hxb, le_max_left r 0]
      exact hx (abs_le.mp hxabs)
    have h1 : M - g 0 < ε * driftBarrier μ x := hKgt hxK
    have h2 := hMw x
    dsimp only [g]
    linarith
  obtain ⟨x₀, _, hx₀max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), neg_nonpos.mpr hR.le, hR.le⟩ hg_cont.continuousOn
  refine ⟨x₀, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact hx₀max hx
  · exact (houtside x hx).le.trans (hx₀max ⟨neg_nonpos.mpr hR.le, hR.le⟩)

private lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax g x₀) (hdiff_nhds : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g y)
    (hd2 : DifferentiableAt ℝ (deriv g) x₀) :
    deriv (deriv g) x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd0 : deriv g x₀ = 0 := hmax.deriv_eq_zero
  have hslope : Tendsto (fun y : ℝ ↦ (y - x₀)⁻¹ * (deriv g y - deriv g x₀)) (𝓝[≠] x₀)
      (𝓝 (deriv (deriv g) x₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2.hasDerivAt).congr fun y ↦ by
      simp [slope_def_field, div_eq_inv_mul]
  have hev1 : ∀ᶠ y in 𝓝[>] x₀, 0 < (y - x₀)⁻¹ * (deriv g y - deriv g x₀) :=
    (hslope.mono_left (nhdsWithin_mono x₀ fun _ hy ↦ ne_of_gt hy)).eventually (Ioi_mem_nhds hpos)
  have hev2 : ∀ᶠ y in 𝓝[>] x₀, DifferentiableAt ℝ g y :=
    hdiff_nhds.filter_mono nhdsWithin_le_nhds
  have hev3 : ∀ᶠ y in 𝓝[>] x₀, g y ≤ g x₀ :=
    hmax.filter_mono nhdsWithin_le_nhds
  have hev_all := hev1.and (hev2.and hev3)
  rw [eventually_nhdsWithin_iff] at hev_all
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev_all
  let b : ℝ := x₀ + r / 2
  have hxb : x₀ < b := by dsimp only [b]; linarith
  have hmem : ∀ y ∈ Ioc x₀ b, DifferentiableAt ℝ g y ∧ g y ≤ g x₀ ∧ 0 < deriv g y := fun y hy ↦ by
    have hyball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      have hyb : y ≤ x₀ + r / 2 := hy.2
      linarith
    obtain ⟨h1, h2, h3⟩ := hball hyball hy.1
    rw [hd0, sub_zero] at h1
    have hdiv : 0 < deriv g y := by
      have hsub : 0 < y - x₀ := sub_pos.mpr hy.1
      have := mul_pos hsub h1
      rwa [← mul_assoc, mul_inv_cancel₀ hsub.ne', one_mul] at this
    exact ⟨h2, h3, hdiv⟩
  have hcont : ContinuousOn g (Icc x₀ b) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hlt
    · exact (hdiff_nhds.self_of_nhds).continuousAt.continuousWithinAt
    · exact (hmem y ⟨hlt, hy.2⟩).1.continuousAt.continuousWithinAt
  have hdiffIoo : DifferentiableOn ℝ g (Ioo x₀ b) := fun y hy ↦
    (hmem y ⟨hy.1, hy.2.le⟩).1.differentiableWithinAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_deriv_eq_slope g hxb hcont hdiffIoo
  have hcpos : 0 < deriv g c := (hmem c ⟨hc.1, hc.2.le⟩).2.2
  have hgb : g b ≤ g x₀ := (hmem b ⟨hxb, le_rfl⟩).2.1
  have hnonpos : (g b - g x₀) / (b - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgb) (sub_nonneg.mpr hxb.le)
  linarith

private lemma derivWithin_nonpos_Ici_of_isLocalMax {g : ℝ → ℝ} {z dR : ℝ}
    (hmax : IsLocalMax g z) (hdR : HasDerivWithinAt g dR (Ici z) z) : dR ≤ 0 := by
  have hslope : Tendsto (slope g z) (𝓝[>] z) (𝓝 dR) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hdR).mono_left
      (nhdsWithin_mono z fun _ hy ↦ ⟨hy.le, hy.ne'⟩)
  refine le_of_tendsto hslope ?_
  filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hgt
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr (Set.mem_Ioi.mp hgt).le)

private lemma derivWithin_nonneg_Iic_of_isLocalMax {g : ℝ → ℝ} {z dL : ℝ}
    (hmax : IsLocalMax g z) (hdL : HasDerivWithinAt g dL (Iic z) z) : 0 ≤ dL := by
  have hslope : Tendsto (slope g z) (𝓝[<] z) (𝓝 dL) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hdL).mono_left
      (nhdsWithin_mono z fun _ hy ↦ ⟨hy.le, hy.ne⟩)
  refine ge_of_tendsto hslope ?_
  filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hlt
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hy) (sub_nonpos.mpr (Set.mem_Iio.mp hlt).le)

private lemma nonpos_of_barrier_contradiction {v α : ℝ} (hα : 0 < α) {w : ℝ → ℝ}
    (hw : Continuous w) (hbdd : BddAbove (Set.range w))
    (hstep : ∀ (μ c₀ : ℝ), 0 < μ → μ < driftDecayRate v α → 0 < c₀ →
      (∀ x : ℝ, c₀ * driftBarrier μ x ≤ driftEllipticOp v α (driftBarrier μ) x) →
      ∀ (ε x₀ : ℝ), 0 < ε →
        (∀ x : ℝ, w x - ε * driftBarrier μ x ≤ w x₀ - ε * driftBarrier μ x₀) →
        0 < w x₀ - ε * driftBarrier μ x₀ → False) :
    ∀ x : ℝ, w x ≤ 0 := by
  set μ : ℝ := driftDecayRate v α / 2
  have hμ0 : 0 < μ := half_pos (driftDecayRate_pos hα)
  have hμlt : μ < driftDecayRate v α := half_lt_self (driftDecayRate_pos hα)
  obtain ⟨c₀, hc₀, hbar⟩ := driftEllipticOp_driftBarrier_ge hα hμ0.le hμlt
  have hε_le : ∀ ε : ℝ, 0 < ε → ∀ x : ℝ, w x - ε * driftBarrier μ x ≤ 0 := by
    intro ε hε
    obtain ⟨x₀, hx₀max⟩ := exists_globalMax_sub_mul_driftBarrier hw hbdd hμ0 hε
    by_cases hg0 : w x₀ - ε * driftBarrier μ x₀ ≤ 0
    · exact fun x ↦ (hx₀max x).trans hg0
    · exact False.elim (hstep μ c₀ hμ0 hμlt hc₀ hbar ε x₀ hε hx₀max (lt_of_not_ge hg0))
  intro x
  by_contra hxpos
  push Not at hxpos
  set ε : ℝ := w x / (2 * driftBarrier μ x)
  have hε : 0 < ε := div_pos hxpos (mul_pos zero_lt_two (driftBarrier_pos μ x))
  have hcontra := hε_le ε hε x
  have hmul : ε * driftBarrier μ x = w x / 2 := by
    simp only [ε, div_mul_eq_mul_div, mul_comm (w x), mul_div_assoc]
    have hne : driftBarrier μ x ≠ 0 := (driftBarrier_pos μ x).ne'
    field_simp [hne]
  linarith

private lemma false_of_localMax_sub_mul_driftBarrier {v α μ c₀ ε x₀ : ℝ} (hα : 0 < α)
    (hc₀ : 0 < c₀) (hε : 0 < ε)
    (hbar : c₀ * driftBarrier μ x₀ ≤ driftEllipticOp v α (driftBarrier μ) x₀)
    {u : ℝ → ℝ} (hg0 : 0 < u x₀ - ε * driftBarrier μ x₀)
    (hmax : IsLocalMax (fun y ↦ u y - ε * driftBarrier μ y) x₀)
    (hudiff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ u y)
    (hud2 : DifferentiableAt ℝ (deriv u) x₀)
    (huop : driftEllipticOp v α u x₀ ≤ 0) : False := by
  let g : ℝ → ℝ := fun y ↦ u y - ε * driftBarrier μ y
  have hψdiff : ∀ y : ℝ, DifferentiableAt ℝ (fun t ↦ ε * driftBarrier μ t) y := fun y ↦
    ((differentiable_driftBarrier μ y).const_mul ε)
  have hψd2 : DifferentiableAt ℝ (deriv (fun t ↦ ε * driftBarrier μ t)) x₀ := by
    rw [deriv_const_mul_field' ε]
    exact ((contDiff_driftBarrier μ).of_le le_top |>.differentiable_deriv_two x₀).const_mul ε
  have hgdiff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g y :=
    hudiff.mono fun y hy ↦ hy.sub (hψdiff y)
  have hdeq : deriv g =ᶠ[𝓝 x₀] deriv u - deriv (fun t ↦ ε * driftBarrier μ t) :=
    hudiff.mono fun y hy ↦ deriv_sub hy (hψdiff y)
  have hgd2 : DifferentiableAt ℝ (deriv g) x₀ :=
    (hud2.sub hψd2).congr_of_eventuallyEq hdeq
  have hddg : deriv (deriv g) x₀ ≤ 0 := deriv_deriv_nonpos_of_isLocalMax hmax hgdiff hgd2
  have hdg0 : deriv g x₀ = 0 := hmax.deriv_eq_zero
  have hop_ge : α * g x₀ ≤ driftEllipticOp v α g x₀ := by
    rw [driftEllipticOp_apply, hdg0, mul_zero, sub_zero]
    linarith
  have hop_split : driftEllipticOp v α g x₀ =
      driftEllipticOp v α u x₀ - ε * driftEllipticOp v α (driftBarrier μ) x₀ := by
    rw [show g = u - (fun t ↦ ε * driftBarrier μ t) from rfl,
      driftEllipticOp_sub (hudiff.mono fun y hy ↦ ⟨hy, hψdiff y⟩) hud2 hψd2,
      driftEllipticOp_const_mul]
  have hb2 : 2 * c₀ ≤ driftEllipticOp v α (driftBarrier μ) x₀ :=
    (mul_le_mul_of_nonneg_right (two_le_driftBarrier μ x₀) hc₀.le).trans (by linarith [hbar])
  have hεb : ε * (2 * c₀) ≤ ε * driftEllipticOp v α (driftBarrier μ) x₀ :=
    mul_le_mul_of_nonneg_left hb2 hε.le
  have hop_lt : driftEllipticOp v α g x₀ < 0 := by linarith [huop, mul_pos hε hc₀, hεb]
  have hpos : 0 < α * g x₀ := mul_pos hα hg0
  linarith

/-- **Whole-Line Maximum Principle with Supporting Smooth Subsolutions**: if `0 < α`,
`w : ℝ → ℝ` is continuous and bounded above, and at every `x` with `0 < w x` there is a local
`C²` supporting subsolution `u ≤ᶠ[𝓝 x] w` with `u x = w x` and `driftEllipticOp v α u x ≤ 0`,
then `w ≤ 0` everywhere. This handles `max` of smooth subsolutions without extra corner checks. -/
theorem nonpos_of_bddAbove_of_sup_subsolution {v α : ℝ} (hα : 0 < α) {w : ℝ → ℝ}
    (hw : Continuous w) (hbdd : BddAbove (Set.range w))
    (hsup : ∀ x : ℝ, 0 < w x → ∃ u : ℝ → ℝ, u x = w x ∧ (u ≤ᶠ[𝓝 x] w) ∧
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) ∧ DifferentiableAt ℝ (deriv u) x ∧
      driftEllipticOp v α u x ≤ 0) :
    ∀ x : ℝ, w x ≤ 0 := by
  refine nonpos_of_barrier_contradiction (v := v) hα hw hbdd
    fun μ c₀ _ _ hc₀ hbar ε x₀ hε hx₀max hg0 ↦ ?_
  have hw0 : 0 < w x₀ := by linarith [mul_pos hε (driftBarrier_pos μ x₀)]
  obtain ⟨u, hux₀, hule, hudiff, hud2, huop⟩ := hsup x₀ hw0
  have hmax : IsLocalMax (fun y ↦ u y - ε * driftBarrier μ y) x₀ := by
    filter_upwards [hule] with y hy
    calc
      u y - ε * driftBarrier μ y ≤ w y - ε * driftBarrier μ y := sub_le_sub_right hy _
      _ ≤ w x₀ - ε * driftBarrier μ x₀ := hx₀max y
      _ = u x₀ - ε * driftBarrier μ x₀ := by rw [hux₀]
  exact false_of_localMax_sub_mul_driftBarrier hα hc₀ hε (hbar x₀) (by rwa [hux₀])
    hmax hudiff hud2 huop

/-- **Smooth Whole-Line Maximum Principle**: if `0 < α`, `w : ℝ → ℝ` is `C²` (everywhere
differentiable with differentiable `deriv w`), bounded above, and `driftEllipticOp v α w x ≤ 0`
whenever `0 < w x`, then `w ≤ 0` everywhere. -/
theorem nonpos_of_bddAbove_of_driftEllipticOp_nonpos {v α : ℝ} (hα : 0 < α) {w : ℝ → ℝ}
    (hbdd : BddAbove (Set.range w)) (hd1 : Differentiable ℝ w)
    (hd2 : Differentiable ℝ (deriv w))
    (hop : ∀ x : ℝ, 0 < w x → driftEllipticOp v α w x ≤ 0) :
    ∀ x : ℝ, w x ≤ 0 :=
  nonpos_of_bddAbove_of_sup_subsolution hα hd1.continuous hbdd fun x hx ↦
    ⟨w, rfl, Eventually.of_forall fun _ ↦ le_rfl, Eventually.of_forall hd1, hd2 x, hop x hx⟩

/-- **Piecewise-`C²` Maximum Principle with Strict Corners**: if `0 < α`, `F : Set ℝ` is closed,
`w : ℝ → ℝ` is continuous and bounded above, `C²` on `Fᶜ` with `driftEllipticOp v α w x ≤ 0`
whenever `x ∉ F` and `0 < w x`, and at every corner `z ∈ F` with `0 < w z` the one-sided
derivatives satisfy `dL < dR`, then `w ≤ 0` everywhere. -/
theorem nonpos_of_piecewise_strict_corner {v α : ℝ} (hα : 0 < α) {F : Set ℝ} (hF : IsClosed F)
    {w : ℝ → ℝ} (hw : Continuous w) (hbdd : BddAbove (Set.range w))
    (hsmooth : ∀ x ∉ F, DifferentiableAt ℝ w x ∧ DifferentiableAt ℝ (deriv w) x ∧
      (0 < w x → driftEllipticOp v α w x ≤ 0))
    (hcorner : ∀ z ∈ F, 0 < w z → ∃ dL dR : ℝ,
      HasDerivWithinAt w dL (Iic z) z ∧ HasDerivWithinAt w dR (Ici z) z ∧ dL < dR) :
    ∀ x : ℝ, w x ≤ 0 := by
  refine nonpos_of_barrier_contradiction (v := v) hα hw hbdd
    fun μ c₀ _ _ hc₀ hbar ε x₀ hε hx₀max hg0 ↦ ?_
  have hw0 : 0 < w x₀ := by linarith [mul_pos hε (driftBarrier_pos μ x₀)]
  let g : ℝ → ℝ := fun y ↦ w y - ε * driftBarrier μ y
  have hmax : IsLocalMax g x₀ := Filter.Eventually.of_forall hx₀max
  have hψdiff : ∀ y : ℝ, HasDerivAt (fun t ↦ ε * driftBarrier μ t)
      (ε * deriv (driftBarrier μ) y) y := fun y ↦
    ((differentiable_driftBarrier μ y).hasDerivAt.const_mul ε)
  by_cases hx₀F : x₀ ∈ F
  · obtain ⟨dL, dR, hdL, hdR, hdlt⟩ := hcorner x₀ hx₀F hw0
    have hgL : HasDerivWithinAt g (dL - ε * deriv (driftBarrier μ) x₀) (Iic x₀) x₀ :=
      hdL.sub (hψdiff x₀).hasDerivWithinAt
    have hgR : HasDerivWithinAt g (dR - ε * deriv (driftBarrier μ) x₀) (Ici x₀) x₀ :=
      hdR.sub (hψdiff x₀).hasDerivWithinAt
    have h0L := derivWithin_nonneg_Iic_of_isLocalMax hmax hgL
    have hR0 := derivWithin_nonpos_Ici_of_isLocalMax hmax hgR
    linarith
  · have hopen : Fᶜ ∈ 𝓝 x₀ := hF.isOpen_compl.mem_nhds hx₀F
    have hwdiff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ w y := by
      filter_upwards [hopen] with y hy
      exact (hsmooth y hy).1
    obtain ⟨_, hwd2, hwop⟩ := hsmooth x₀ hx₀F
    exact false_of_localMax_sub_mul_driftBarrier hα hc₀ hε (hbar x₀) hg0 hmax hwdiff hwd2
      (hwop hw0)

/-- **Piecewise-`C²` Maximum Principle with Non-Strict Corners**: if `0 < α`, `F : Finset ℝ`,
`w : ℝ → ℝ` is continuous and bounded above, `C²` on `(F : Set ℝ)ᶜ` with
`driftEllipticOp v α w x ≤ 0` whenever `x ∉ F` and `0 < w x`, and at every corner `z ∈ F` with
`0 < w z` the one-sided derivatives satisfy either `dL < dR` or `dL ≤ dR` with
`Tendsto (deriv w) (𝓝[<] z) (𝓝 dL)`, then `w ≤ 0` everywhere. -/
theorem nonpos_of_piecewise_driftEllipticOp_nonpos {v α : ℝ} (hα : 0 < α) (F : Finset ℝ)
    {w : ℝ → ℝ} (hw : Continuous w) (hbdd : BddAbove (Set.range w))
    (hsmooth : ∀ x ∉ F, DifferentiableAt ℝ w x ∧ DifferentiableAt ℝ (deriv w) x ∧
      (0 < w x → driftEllipticOp v α w x ≤ 0))
    (hcorner : ∀ z ∈ F, 0 < w z → ∃ dL dR : ℝ,
      HasDerivWithinAt w dL (Iic z) z ∧ HasDerivWithinAt w dR (Ici z) z ∧
        (dL < dR ∨ (dL ≤ dR ∧ Tendsto (deriv w) (𝓝[<] z) (𝓝 dL)))) :
    ∀ x : ℝ, w x ≤ 0 := by
  refine nonpos_of_barrier_contradiction (v := v) hα hw hbdd
    fun μ c₀ _ _ hc₀ hbar ε x₀ hε hx₀max hg0 ↦ ?_
  have hw0 : 0 < w x₀ := by linarith [mul_pos hε (driftBarrier_pos μ x₀)]
  let g : ℝ → ℝ := fun y ↦ w y - ε * driftBarrier μ y
  have hψdiff : ∀ y : ℝ, HasDerivAt (fun t ↦ ε * driftBarrier μ t)
      (ε * deriv (driftBarrier μ) y) y := fun y ↦
    ((differentiable_driftBarrier μ y).hasDerivAt.const_mul ε)
  have hψd2 : ∀ y : ℝ, DifferentiableAt ℝ (deriv (fun t ↦ ε * driftBarrier μ t)) y := fun y ↦ by
    rw [deriv_const_mul_field' ε]
    exact ((contDiff_driftBarrier μ).of_le le_top |>.differentiable_deriv_two y).const_mul ε
  have hg_cont : Continuous g := hw.sub (continuous_const.mul (continuous_driftBarrier μ))
  have hmax : IsLocalMax g x₀ := Filter.Eventually.of_forall hx₀max
  by_cases hx₀F : x₀ ∈ F
  · obtain ⟨dL, dR, hdL, hdR, hjump⟩ := hcorner x₀ hx₀F hw0
    have hgL : HasDerivWithinAt g (dL - ε * deriv (driftBarrier μ) x₀) (Iic x₀) x₀ :=
      hdL.sub (hψdiff x₀).hasDerivWithinAt
    have hgR : HasDerivWithinAt g (dR - ε * deriv (driftBarrier μ) x₀) (Ici x₀) x₀ :=
      hdR.sub (hψdiff x₀).hasDerivWithinAt
    have h0L := derivWithin_nonneg_Iic_of_isLocalMax hmax hgL
    have hR0 := derivWithin_nonpos_Ici_of_isLocalMax hmax hgR
    rcases hjump with hdlt | ⟨hdle, hlimL⟩
    · exact False.elim (by linarith)
    · have hdL_eq : dL = ε * deriv (driftBarrier μ) x₀ := by linarith
      have hlim_g : Tendsto (deriv g) (𝓝[<] x₀) (𝓝 0) := by
        have hev_eq : deriv g =ᶠ[𝓝[<] x₀]
            fun y ↦ deriv w y - ε * deriv (driftBarrier μ) y := by
          have hopen : ((F.erase x₀ : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 x₀ :=
            (F.erase x₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
          filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with y hyF hylt
          have hy_not : y ∉ F := by
            intro hymem
            have hy_ne : y ≠ x₀ := (Set.mem_Iio.mp hylt).ne
            exact hyF (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy_ne, hymem⟩))
          dsimp only [g]
          rw [deriv_fun_sub (hsmooth y hy_not).1 (hψdiff y).differentiableAt, (hψdiff y).deriv]
        have hψ_cont : Continuous fun y ↦ ε * deriv (driftBarrier μ) y := by
          rw [show (fun y ↦ ε * deriv (driftBarrier μ) y) =
              fun y ↦ ε * (μ * Real.exp (μ * y) - μ * Real.exp (-μ * y)) from
            funext fun y ↦ by rw [deriv_driftBarrier]]
          exact continuous_const.mul ((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
            (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))))
        have hsub : Tendsto (fun y ↦ deriv w y - ε * deriv (driftBarrier μ) y) (𝓝[<] x₀)
            (𝓝 (dL - ε * deriv (driftBarrier μ) x₀)) :=
          hlimL.sub (hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        rw [hdL_eq, sub_self] at hsub
        exact hsub.congr' (EventuallyEq.symm hev_eq)
      have hopen : ((F.erase x₀ : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 x₀ :=
        (F.erase x₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hopen
      let g' : ℝ → ℝ := fun y ↦ if y = x₀ then 0 else deriv g y
      have hmem_not : ∀ n : ℕ, ∀ y ∈ Ioo (x₀ - δ / (n + 2)) x₀, y ∉ F := fun n y hy hyF ↦ by
        have hyball : y ∈ Metric.ball x₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
          have h1 : x₀ - y < δ / (n + 2 : ℝ) := by linarith [hy.1]
          have h2 : δ / (n + 2 : ℝ) < δ :=
            div_lt_self hδ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
          linarith
        exact hδball hyball (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy.2.ne, hyF⟩))
      have hg'_smooth : ∀ y : ℝ, y ∉ F → y ≠ x₀ →
          HasDerivAt g' (deriv (deriv g) y) y ∧ ContinuousAt g' y := fun y hyF hyne ↦ by
        have hnhds : ((F : Set ℝ)ᶜ ∩ {x₀}ᶜ) ∈ 𝓝 y :=
          (F.finite_toSet.isClosed.isOpen_compl.inter
            isClosed_singleton.isOpen_compl).mem_nhds ⟨by simpa using hyF, hyne⟩
        have hdeq : g' =ᶠ[𝓝 y] fun t ↦ deriv w t - ε * deriv (driftBarrier μ) t := by
          filter_upwards [hnhds] with t ⟨htF, htne⟩
          have htF' : t ∉ F := by simpa using htF
          have htne' : t ≠ x₀ := by simpa using htne
          simp only [g', htne', ↓reduceIte, g]
          rw [deriv_fun_sub (hsmooth t htF').1 (hψdiff t).differentiableAt, (hψdiff t).deriv]
        have hdw_eq : deriv g =ᶠ[𝓝 y] fun t ↦ deriv w t - ε * deriv (driftBarrier μ) t := by
          filter_upwards [hnhds] with t ⟨htF, _⟩
          have htF' : t ∉ F := by simpa using htF
          dsimp only [g]
          rw [deriv_fun_sub (hsmooth t htF').1 (hψdiff t).differentiableAt, (hψdiff t).deriv]
        have hd_diff :
            DifferentiableAt ℝ (fun t ↦ deriv w t - ε * deriv (driftBarrier μ) t) y := by
          have h1 := (hsmooth y hyF).2.1
          have h2 : DifferentiableAt ℝ (fun t ↦ ε * deriv (driftBarrier μ) t) y := by
            rw [show (fun t ↦ ε * deriv (driftBarrier μ) t) =
                deriv (fun t ↦ ε * driftBarrier μ t) from (deriv_const_mul_field' ε).symm]
            exact hψd2 y
          exact h1.sub h2
        have hg'd : DifferentiableAt ℝ g' y := hd_diff.congr_of_eventuallyEq hdeq
        have hder_eq : deriv g' y = deriv (deriv g) y :=
          (hdeq.trans hdw_eq.symm).deriv_eq
        exact ⟨hder_eq ▸ hg'd.hasDerivAt, hg'd.continuousAt⟩
      have hseq : ∀ n : ℕ, ∃ c₂ ∈ Ioo (x₀ - δ / (n + 2)) x₀,
          deriv (deriv g) c₂ ≤ 0 := fun n ↦ by
        set a : ℝ := x₀ - δ / (n + 2)
        have ha_lt : a < x₀ := by
          have : 0 < δ / (n + 2 : ℝ) := by positivity
          linarith
        have hdiff_Ioo : ∀ y ∈ Ioo a x₀, HasDerivAt g (g' y) y := fun y hy ↦ by
          have hgd : DifferentiableAt ℝ g y :=
            (hsmooth y (hmem_not n y hy)).1.sub (hψdiff y).differentiableAt
          simpa [g', hy.2.ne] using hgd.hasDerivAt
        obtain ⟨c₁, hc₁, hc₁slope⟩ :=
          exists_hasDerivAt_eq_slope g g' ha_lt hg_cont.continuousOn hdiff_Ioo
        have hc₁_nn : 0 ≤ g' c₁ := by
          rw [hc₁slope]
          exact div_nonneg (sub_nonneg.mpr (hx₀max a)) (sub_nonneg.mpr ha_lt.le)
        have hg'_cont : ContinuousOn g' (Icc c₁ x₀) := by
          intro y hy
          rcases eq_or_lt_of_le hy.2 with hyx₀ | hylt
          · rw [hyx₀]
            have hlim_g' : Tendsto g' (𝓝[<] x₀) (𝓝 (g' x₀)) := by
              rw [show g' x₀ = 0 from by simp [g']]
              refine hlim_g.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with t ht
              simp [g', (Set.mem_Iio.mp ht).ne]
            have hlim_Iic : Tendsto g' (𝓝[Iic x₀] x₀) (𝓝 (g' x₀)) := by
              rw [← Iio_union_right, nhdsWithin_union, tendsto_sup]
              exact ⟨hlim_g', by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds g' x₀⟩
            exact hlim_Iic.mono_left (nhdsWithin_mono x₀ fun t ht ↦ ht.2)
          · exact (hg'_smooth y
              (hmem_not n y ⟨hc₁.1.trans_le hy.1, hylt⟩) hylt.ne).2.continuousWithinAt
        have hg'_diff : ∀ y ∈ Ioo c₁ x₀, HasDerivAt g' (deriv (deriv g) y) y := fun y hy ↦
          (hg'_smooth y (hmem_not n y ⟨hc₁.1.trans hy.1, hy.2⟩) hy.2.ne).1
        obtain ⟨c₂, hc₂, hc₂slope⟩ :=
          exists_hasDerivAt_eq_slope g' (deriv (deriv g)) hc₁.2 hg'_cont hg'_diff
        have hc₂_le : deriv (deriv g) c₂ ≤ 0 := by
          rw [hc₂slope, show g' x₀ = 0 from by simp [g'], zero_sub]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁_nn)
            (sub_nonneg.mpr hc₁.2.le)
        exact ⟨c₂, ⟨hc₁.1.trans hc₂.1, hc₂.2⟩, hc₂_le⟩
      choose c hc_mem hc_dd using hseq
      have hc_tendsto : Tendsto c atTop (𝓝[<] x₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ (hc_mem n).2⟩
        have hlow : Tendsto (fun n : ℕ ↦ x₀ - δ / (n + 2 : ℝ)) atTop (𝓝 x₀) := by
          have h0 : Tendsto (fun n : ℕ ↦ δ / (n + 2 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
          (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le)
      have hw_pos_ev : ∀ᶠ n in atTop, 0 < w (c n) :=
        (hw.continuousAt.tendsto.comp
          (hc_tendsto.mono_right nhdsWithin_le_nhds)).eventually (Ioi_mem_nhds hw0)
      have hlim_lhs : Tendsto (fun n ↦ -v * deriv g (c n) + α * g (c n)) atTop
          (𝓝 (α * g x₀)) := by
        have h1 : Tendsto (fun n ↦ deriv g (c n)) atTop (𝓝 0) := hlim_g.comp hc_tendsto
        have h2 : Tendsto (fun n ↦ g (c n)) atTop (𝓝 (g x₀)) :=
          hg_cont.continuousAt.tendsto.comp (hc_tendsto.mono_right nhdsWithin_le_nhds)
        have hmul := ((tendsto_const_nhds (x := -v)).mul h1).add
          ((tendsto_const_nhds (x := α)).mul h2)
        simpa only [mul_zero, zero_add] using hmul
      have h_ev_le : ∀ᶠ n in atTop, -v * deriv g (c n) + α * g (c n) ≤ -2 * ε * c₀ := by
        filter_upwards [hw_pos_ev] with n hwn
        have hcn_not : c n ∉ F := hmem_not n (c n) (hc_mem n)
        have hopen_n : ((F : Set ℝ)ᶜ) ∈ 𝓝 (c n) :=
          F.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hcn_not)
        have hwdiff_n : ∀ᶠ y in 𝓝 (c n), DifferentiableAt ℝ w y := by
          filter_upwards [hopen_n] with y hy
          exact (hsmooth y (by simpa using hy)).1
        have hwd2_n : DifferentiableAt ℝ (deriv w) (c n) := (hsmooth (c n) hcn_not).2.1
        have hop_n : driftEllipticOp v α w (c n) ≤ 0 := (hsmooth (c n) hcn_not).2.2 hwn
        have hsplit_n : driftEllipticOp v α g (c n) =
            driftEllipticOp v α w (c n) - ε * driftEllipticOp v α (driftBarrier μ) (c n) := by
          rw [show g = w - (fun t ↦ ε * driftBarrier μ t) from rfl,
            driftEllipticOp_sub (hwdiff_n.mono fun y hy ↦ ⟨hy, (hψdiff y).differentiableAt⟩)
              hwd2_n (hψd2 (c n)),
            driftEllipticOp_const_mul]
        have hbar_n : 2 * c₀ ≤ driftEllipticOp v α (driftBarrier μ) (c n) :=
          (mul_le_mul_of_nonneg_right (two_le_driftBarrier μ (c n)) hc₀.le).trans
            (by linarith [hbar (c n)])
        have hεb_n : ε * (2 * c₀) ≤ ε * driftEllipticOp v α (driftBarrier μ) (c n) :=
          mul_le_mul_of_nonneg_left hbar_n hε.le
        have hop_g_le : driftEllipticOp v α g (c n) ≤ -2 * ε * c₀ := by
          linarith
        have hop_g_ge : -v * deriv g (c n) + α * g (c n) ≤ driftEllipticOp v α g (c n) := by
          rw [driftEllipticOp_apply]
          linarith [hc_dd n]
        exact hop_g_ge.trans hop_g_le
      have hlim_ineq : α * g x₀ ≤ -2 * ε * c₀ :=
        le_of_tendsto hlim_lhs h_ev_le
      have hpos_lhs : 0 < α * g x₀ := mul_pos hα hg0
      have hneg_rhs : -2 * ε * c₀ < 0 := by nlinarith
      linarith
  · have hopen : ((F : Set ℝ)ᶜ) ∈ 𝓝 x₀ :=
      F.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hx₀F)
    have hwdiff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ w y := by
      filter_upwards [hopen] with y hy
      exact (hsmooth y (by simpa using hy)).1
    obtain ⟨_, hwd2, hwop⟩ := hsmooth x₀ hx₀F
    exact false_of_localMax_sub_mul_driftBarrier hα hc₀ hε (hbar x₀) hg0 hmax hwdiff hwd2
      (hwop hw0)

end MaximumPrinciple

/-! ### 4. Resolvent Comparison and Uniqueness Theorems -/

section Comparison

/-- **Smooth Subsolution Comparison**: if `0 < α`, `u` is `C²` and bounded above, and
`driftEllipticOp v α u x ≤ h x` whenever `driftResolventBCF v α hα h x < u x`, then
`u ≤ driftResolventBCF v α hα h`. -/
theorem le_driftResolventBCF_of_subsolution {v α : ℝ} (hα : 0 < α) (h : ℝ →ᵇ ℝ) {u : ℝ → ℝ}
    (hbdd : BddAbove (Set.range u)) (hd1 : Differentiable ℝ u) (hd2 : Differentiable ℝ (deriv u))
    (hop : ∀ x : ℝ, driftResolventBCF v α hα h x < u x → driftEllipticOp v α u x ≤ h x) :
    ∀ x : ℝ, u x ≤ driftResolventBCF v α hα h x := by
  let R : ℝ →ᵇ ℝ := driftResolventBCF v α hα h
  let r : ℝ → ℝ := R
  have hRcd : ContDiff ℝ 2 r := contDiff_driftResolventBCF v α hα h
  have hw_bdd : BddAbove (Set.range (u - r)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M + ‖R‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 : u x ≤ M := hM ⟨x, rfl⟩
    have h2 : -r x ≤ ‖R‖ :=
      (neg_le_abs (R x)).trans (by simpa [Real.norm_eq_abs] using R.norm_coe_le_norm x)
    change u x - r x ≤ M + ‖R‖
    linarith
  have hRd1 : Differentiable ℝ r := hRcd.differentiable (by simp)
  have hRd2 : Differentiable ℝ (deriv r) := hRcd.differentiable_deriv_two
  have hw_d1 : Differentiable ℝ (u - r) := hd1.sub hRd1
  have hw_d2 : Differentiable ℝ (deriv (u - r)) := by
    have heq : deriv (u - r) = deriv u - deriv r := funext fun x ↦ deriv_sub (hd1 x) (hRd1 x)
    rw [heq]
    exact hd2.sub hRd2
  have hw_op : ∀ x : ℝ, 0 < (u - r) x → driftEllipticOp v α (u - r) x ≤ 0 := fun x hx ↦ by
    have hxlt : R x < u x := sub_pos.mp hx
    rw [driftEllipticOp_sub (Eventually.of_forall fun y ↦ ⟨hd1 y, hRd1 y⟩) (hd2 x) (hRd2 x),
      show driftEllipticOp v α r x = h x from driftEllipticOp_driftResolventBCF v α hα h x]
    linarith [hop x hxlt]
  intro x
  have hle := nonpos_of_bddAbove_of_driftEllipticOp_nonpos hα hw_bdd hw_d1 hw_d2 hw_op x
  exact sub_nonpos.mp hle

/-- **Smooth Supersolution Comparison**: if `0 < α`, `u` is `C²` and bounded below, and
`h x ≤ driftEllipticOp v α u x` whenever `u x < driftResolventBCF v α hα h x`, then
`driftResolventBCF v α hα h ≤ u`. -/
theorem driftResolventBCF_le_of_supersolution {v α : ℝ} (hα : 0 < α) (h : ℝ →ᵇ ℝ) {u : ℝ → ℝ}
    (hbdd : BddBelow (Set.range u)) (hd1 : Differentiable ℝ u) (hd2 : Differentiable ℝ (deriv u))
    (hop : ∀ x : ℝ, u x < driftResolventBCF v α hα h x → h x ≤ driftEllipticOp v α u x) :
    ∀ x : ℝ, driftResolventBCF v α hα h x ≤ u x := by
  have hbdd_neg : BddAbove (Set.range (-u)) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨-m, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_neg (hm ⟨x, rfl⟩)
  have hd2_neg : Differentiable ℝ (deriv (-u)) := by
    have heq : deriv (-u) = -deriv u := funext fun x ↦ deriv.neg
    rw [heq]
    exact hd2.neg
  have hsub := le_driftResolventBCF_of_subsolution hα (-h) hbdd_neg hd1.neg hd2_neg fun x hx ↦ by
    have hlt : u x < driftResolventBCF v α hα h x := by
      have : -driftResolventBCF v α hα h x < -u x := by simpa using hx
      linarith
    rw [driftEllipticOp_neg, neg_apply]
    exact neg_le_neg (hop x hlt)
  intro x
  have := hsub x
  simp only [Pi.neg_apply, driftResolventBCF_neg, neg_apply] at this
  linarith

/-- **Piecewise-`C²` Subsolution Comparison**: if `0 < α`, `F : Finset ℝ`, `u` is continuous,
bounded above, `C²` on `Fᶜ` with `driftEllipticOp v α u x ≤ h x` when `R x < u x`, and at every
corner `z ∈ F` with `R z < u z` has one-sided derivatives `dL ≤ dR` (either `dL < dR` or left
derivative continuity `Tendsto (deriv u) (𝓝[<] z) (𝓝 dL)`), then `u ≤ R`. -/
theorem le_driftResolventBCF_of_piecewise {v α : ℝ} (hα : 0 < α) (h : ℝ →ᵇ ℝ) (F : Finset ℝ)
    {u : ℝ → ℝ} (hu : Continuous u) (hbdd : BddAbove (Set.range u))
    (hsmooth : ∀ x ∉ F, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
      (driftResolventBCF v α hα h x < u x → driftEllipticOp v α u x ≤ h x))
    (hcorner : ∀ z ∈ F, driftResolventBCF v α hα h z < u z → ∃ dL dR : ℝ,
      HasDerivWithinAt u dL (Iic z) z ∧ HasDerivWithinAt u dR (Ici z) z ∧
        (dL < dR ∨ (dL ≤ dR ∧ Tendsto (deriv u) (𝓝[<] z) (𝓝 dL)))) :
    ∀ x : ℝ, u x ≤ driftResolventBCF v α hα h x := by
  let R : ℝ →ᵇ ℝ := driftResolventBCF v α hα h
  let r : ℝ → ℝ := R
  have hRcd : ContDiff ℝ 2 r := contDiff_driftResolventBCF v α hα h
  have hw_bdd : BddAbove (Set.range (u - r)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M + ‖R‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 : u x ≤ M := hM ⟨x, rfl⟩
    have h2 : -r x ≤ ‖R‖ :=
      (neg_le_abs (R x)).trans (by simpa [Real.norm_eq_abs] using R.norm_coe_le_norm x)
    change u x - r x ≤ M + ‖R‖
    linarith
  have hRd1 : Differentiable ℝ r := hRcd.differentiable (by simp)
  have hRd2 : Differentiable ℝ (deriv r) := hRcd.differentiable_deriv_two
  have hw_cont : Continuous (u - r) := hu.sub hRd1.continuous
  have hw_smooth : ∀ x ∉ F, DifferentiableAt ℝ (u - r) x ∧ DifferentiableAt ℝ (deriv (u - r)) x ∧
      (0 < (u - r) x → driftEllipticOp v α (u - r) x ≤ 0) := by
    intro x hxF
    have hopen : ((F : Set ℝ)ᶜ) ∈ 𝓝 x :=
      F.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hxF)
    have hudiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y := by
      filter_upwards [hopen] with y hy
      exact (hsmooth y (by simpa using hy)).1
    obtain ⟨hud1, hud2, huop⟩ := hsmooth x hxF
    have hdeq : deriv (u - r) =ᶠ[𝓝 x] deriv u - deriv r := by
      filter_upwards [hudiff] with y hy
      exact deriv_sub hy (hRd1 y)
    have hwd2 : DifferentiableAt ℝ (deriv (u - r)) x :=
      (hud2.sub (hRd2 x)).congr_of_eventuallyEq hdeq
    refine ⟨hud1.sub (hRd1 x), hwd2, fun hxpos ↦ ?_⟩
    rw [driftEllipticOp_sub (hudiff.mono fun y hy ↦ ⟨hy, hRd1 y⟩) hud2 (hRd2 x),
      show driftEllipticOp v α r x = h x from driftEllipticOp_driftResolventBCF v α hα h x]
    linarith [huop (sub_pos.mp hxpos)]
  have hw_corner : ∀ z ∈ F, 0 < (u - r) z → ∃ dL dR : ℝ,
      HasDerivWithinAt (u - r) dL (Iic z) z ∧ HasDerivWithinAt (u - r) dR (Ici z) z ∧
        (dL < dR ∨ (dL ≤ dR ∧ Tendsto (deriv (u - r)) (𝓝[<] z) (𝓝 dL))) := by
    intro z hzF hzpos
    obtain ⟨dL, dR, hdL, hdR, hjump⟩ := hcorner z hzF (sub_pos.mp hzpos)
    refine ⟨dL - deriv r z, dR - deriv r z,
      hdL.sub (hRd1 z).hasDerivAt.hasDerivWithinAt,
      hdR.sub (hRd1 z).hasDerivAt.hasDerivWithinAt, ?_⟩
    rcases hjump with hlt | ⟨hle, hlim⟩
    · exact Or.inl (sub_lt_sub_right hlt _)
    · refine Or.inr ⟨sub_le_sub_right hle _, ?_⟩
      have hopen : ((F.erase z : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 z :=
        (F.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have hev_eq : deriv (u - r) =ᶠ[𝓝[<] z] fun y ↦ deriv u y - deriv r y := by
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with y hyF hylt
        have hy_not : y ∉ F := by
          intro hymem
          exact hyF (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨(Set.mem_Iio.mp hylt).ne, hymem⟩))
        exact deriv_sub (hsmooth y hy_not).1 (hRd1 y)
      have hR_cont : Continuous (deriv r) := hRd2.continuous
      have hsub := hlim.sub (hR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      exact hsub.congr' hev_eq.symm
  intro x
  exact sub_nonpos.mp (nonpos_of_piecewise_driftEllipticOp_nonpos hα F hw_cont hw_bdd
    hw_smooth hw_corner x)

/-- **Piecewise-`C²` Supersolution Comparison**: if `0 < α`, `F : Finset ℝ`, `u` is continuous,
bounded below, `C²` on `Fᶜ` with `h x ≤ driftEllipticOp v α u x` when `u x < R x`, and at every
corner `z ∈ F` with `u z < R z` has one-sided derivatives `dR ≤ dL` (either `dR < dL` or left
derivative continuity `Tendsto (deriv u) (𝓝[<] z) (𝓝 dL)`), then `R ≤ u`. -/
theorem driftResolventBCF_le_of_piecewise {v α : ℝ} (hα : 0 < α) (h : ℝ →ᵇ ℝ) (F : Finset ℝ)
    {u : ℝ → ℝ} (hu : Continuous u) (hbdd : BddBelow (Set.range u))
    (hsmooth : ∀ x ∉ F, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
      (u x < driftResolventBCF v α hα h x → h x ≤ driftEllipticOp v α u x))
    (hcorner : ∀ z ∈ F, u z < driftResolventBCF v α hα h z → ∃ dL dR : ℝ,
      HasDerivWithinAt u dL (Iic z) z ∧ HasDerivWithinAt u dR (Ici z) z ∧
        (dR < dL ∨ (dR ≤ dL ∧ Tendsto (deriv u) (𝓝[<] z) (𝓝 dL)))) :
    ∀ x : ℝ, driftResolventBCF v α hα h x ≤ u x := by
  have hbdd_neg : BddAbove (Set.range (-u)) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨-m, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_neg (hm ⟨x, rfl⟩)
  have hsub := le_driftResolventBCF_of_piecewise hα (-h) F hu.neg hbdd_neg
    (fun x hxF ↦ by
      obtain ⟨hd1, hd2, hop⟩ := hsmooth x hxF
      have hdeq : deriv (-u) = -deriv u := funext fun y ↦ deriv.neg
      have hd2_neg : DifferentiableAt ℝ (deriv (-u)) x := by
        rw [hdeq]
        exact hd2.neg
      refine ⟨hd1.neg, hd2_neg, fun hlt ↦ ?_⟩
      have hlt' : u x < driftResolventBCF v α hα h x := by
        have : -driftResolventBCF v α hα h x < -u x := by simpa using hlt
        linarith
      rw [driftEllipticOp_neg, neg_apply]
      exact neg_le_neg (hop hlt'))
    (fun z hzF hzlt ↦ by
      have hzlt' : u z < driftResolventBCF v α hα h z := by
        have : -driftResolventBCF v α hα h z < -u z := by simpa using hzlt
        linarith
      obtain ⟨dL, dR, hdL, hdR, hjump⟩ := hcorner z hzF hzlt'
      refine ⟨-dL, -dR, hdL.neg, hdR.neg, ?_⟩
      rcases hjump with hlt | ⟨hle, hlim⟩
      · exact Or.inl (neg_lt_neg hlt)
      · refine Or.inr ⟨neg_le_neg hle, ?_⟩
        have hdeq : deriv (-u) = -deriv u := funext fun y ↦ deriv.neg
        rw [hdeq]
        exact hlim.neg)
  intro x
  have := hsub x
  simp only [Pi.neg_apply, driftResolventBCF_neg, neg_apply] at this
  linarith

/-- **Whole-Line ODE Uniqueness**: any bounded `C²` solution `u : ℝ → ℝ` to
`-u'' - v * u' + α * u = h` (`α > 0`, `h : ℝ →ᵇ ℝ`) equals `driftResolventBCF v α hα h`. -/
theorem eq_driftResolventBCF_of_ode {v α : ℝ} (hα : 0 < α) (h : ℝ →ᵇ ℝ) {u : ℝ → ℝ}
    (hbdd : BddAbove (Set.range (fun x ↦ |u x|)))
    (hd1 : Differentiable ℝ u) (hd2 : Differentiable ℝ (deriv u))
    (hode : ∀ x : ℝ, driftEllipticOp v α u x = h x) :
    ∀ x : ℝ, u x = driftResolventBCF v α hα h x := by
  obtain ⟨M, hM⟩ := hbdd
  have hup : BddAbove (Set.range u) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hM ⟨x, rfl⟩)⟩
  have hlo : BddBelow (Set.range u) := ⟨-M, by
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (hM ⟨x, rfl⟩)⟩
  have hle := le_driftResolventBCF_of_subsolution hα h hup hd1 hd2 fun x _ ↦ (hode x).le
  have hge := driftResolventBCF_le_of_supersolution hα h hlo hd1 hd2 fun x _ ↦ (hode x).ge
  exact fun x ↦ le_antisymm (hle x) (hge x)

/-- **Comparison between Two Smooth Functions**: if `0 < α`, `u₁ - u₂` is bounded above, and
`driftEllipticOp v α u₁ x ≤ driftEllipticOp v α u₂ x` whenever `u₂ x < u₁ x`, then `u₁ ≤ u₂`. -/
theorem le_of_driftEllipticOp_le {v α : ℝ} (hα : 0 < α) {u₁ u₂ : ℝ → ℝ}
    (hbdd : BddAbove (Set.range (u₁ - u₂)))
    (hd1₁ : Differentiable ℝ u₁) (hd2₁ : Differentiable ℝ (deriv u₁))
    (hd1₂ : Differentiable ℝ u₂) (hd2₂ : Differentiable ℝ (deriv u₂))
    (hle : ∀ x : ℝ, u₂ x < u₁ x → driftEllipticOp v α u₁ x ≤ driftEllipticOp v α u₂ x) :
    ∀ x : ℝ, u₁ x ≤ u₂ x := by
  have hd1 : Differentiable ℝ (u₁ - u₂) := hd1₁.sub hd1₂
  have hd2 : Differentiable ℝ (deriv (u₁ - u₂)) := by
    have heq : deriv (u₁ - u₂) = deriv u₁ - deriv u₂ :=
      funext fun x ↦ deriv_sub (hd1₁ x) (hd1₂ x)
    rw [heq]
    exact hd2₁.sub hd2₂
  have hop : ∀ x : ℝ, 0 < (u₁ - u₂) x → driftEllipticOp v α (u₁ - u₂) x ≤ 0 := fun x hx ↦ by
    rw [driftEllipticOp_sub (Eventually.of_forall fun y ↦ ⟨hd1₁ y, hd1₂ y⟩) (hd2₁ x) (hd2₂ x)]
    linarith [hle x (sub_pos.mp hx)]
  intro x
  exact sub_nonpos.mp (nonpos_of_bddAbove_of_driftEllipticOp_nonpos hα hbdd hd1 hd2 hop x)

/-- **Uniqueness for Bounded-Difference Solutions**: if `0 < α`, `|u₁ x - u₂ x|` is bounded above,
and `driftEllipticOp v α u₁ = driftEllipticOp v α u₂`, then `u₁ = u₂`. -/
theorem eq_of_driftEllipticOp_eq {v α : ℝ} (hα : 0 < α) {u₁ u₂ : ℝ → ℝ}
    (hbdd : BddAbove (Set.range (fun x ↦ |u₁ x - u₂ x|)))
    (hd1₁ : Differentiable ℝ u₁) (hd2₁ : Differentiable ℝ (deriv u₁))
    (hd1₂ : Differentiable ℝ u₂) (hd2₂ : Differentiable ℝ (deriv u₂))
    (heq : ∀ x : ℝ, driftEllipticOp v α u₁ x = driftEllipticOp v α u₂ x) :
    u₁ = u₂ := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd12 : BddAbove (Set.range (u₁ - u₂)) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hM ⟨x, rfl⟩)⟩
  have hbdd21 : BddAbove (Set.range (u₂ - u₁)) :=
    ⟨M, by
      rintro _ ⟨x, rfl⟩
      exact (le_abs_self (u₂ x - u₁ x)).trans
        (by simpa [abs_sub_comm] using hM ⟨x, rfl⟩)⟩
  have h12 := le_of_driftEllipticOp_le hα hbdd12 hd1₁ hd2₁ hd1₂ hd2₂ fun x _ ↦ (heq x).le
  have h21 := le_of_driftEllipticOp_le hα hbdd21 hd1₂ hd2₂ hd1₁ hd2₁ fun x _ ↦ (heq x).ge
  exact funext fun x ↦ le_antisymm (h12 x) (h21 x)

end Comparison

/-! ### 5. Non-Vacuity Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Concrete characteristic-root and constant-resolvent witness for `v = 3`, `α = 4`:
`driftGap 3 4 = 5`, `driftRootNeg 3 4 = -4`, `driftRootPos 3 4 = 1`, `driftDecayRate 3 4 = 1`,
and `driftResolventBCF 3 4 (by norm_num) (const ℝ 8) = const ℝ 2`. -/
theorem driftRoots_witness :
    driftGap 3 4 = 5 ∧ driftRootNeg 3 4 = -4 ∧ driftRootPos 3 4 = 1 ∧
      driftDecayRate 3 4 = 1 ∧
      driftResolventBCF 3 4 (by norm_num) (BoundedContinuousFunction.const ℝ 8) =
        BoundedContinuousFunction.const ℝ 2 := by
  have hgap : driftGap 3 4 = 5 := by
    rw [driftGap_def]
    norm_num [Real.sqrt_eq_iff_mul_self_eq]
  have hneg : driftRootNeg 3 4 = -4 := by
    rw [driftRootNeg_def, hgap]
    norm_num
  have hpos : driftRootPos 3 4 = 1 := by
    rw [driftRootPos_def, hgap]
    norm_num
  have hdec : driftDecayRate 3 4 = 1 := by
    rw [driftDecayRate_def, hneg, hpos]
    norm_num
  refine ⟨hgap, hneg, hpos, hdec, ?_⟩
  rw [driftResolventBCF_const]
  norm_num

/-- Concrete piecewise-`C²` subsolution witness for `v = 0`, `α = 1`, `h ≡ 1`:
`u(x) = 1 - 2 * exp (-|x|)` has an upward corner `dL = -2 < 2 = dR` at `0`, satisfies
`-u'' + u = 1` away from `0`, and satisfies `u x ≤ 1 = driftResolventBCF 0 1 _ (const ℝ 1) x`. -/
theorem piecewise_subsolution_witness :
    ∀ x : ℝ, (1 - 2 * Real.exp (-|x|)) ≤
      driftResolventBCF 0 1 zero_lt_one (BoundedContinuousFunction.const ℝ 1) x := by
  let u : ℝ → ℝ := fun x ↦ 1 - 2 * Real.exp (-|x|)
  have hu_cont : Continuous u :=
    continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp continuous_abs.neg))
  have hu_bdd : BddAbove (Set.range u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only [u]
    linarith [Real.exp_pos (-|x|)]
  have hdiff_pos : ∀ x : ℝ, 0 < x →
      HasDerivAt u (2 * Real.exp (-x)) x ∧
        HasDerivAt (deriv u) (-2 * Real.exp (-x)) x := fun x hx ↦ by
    have hev : u =ᶠ[𝓝 x] fun y ↦ 1 - 2 * Real.exp (-y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [u, abs_of_pos hy]
    have hd1 : ∀ y : ℝ, HasDerivAt (fun t ↦ 1 - 2 * Real.exp (-t)) (2 * Real.exp (-y)) y :=
      fun y ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-t)) (-2 * Real.exp (-y)) y := by
          refine ((hasDerivAt_id y).fun_neg.exp.const_mul (2 : ℝ)).congr_deriv ?_
          dsimp only [id_eq]
          ring
        have h2 := (hasDerivAt_const y (1 : ℝ)).fun_sub h1
        refine h2.congr_deriv ?_
        ring
    have hd1u : HasDerivAt u (2 * Real.exp (-x)) x := (hd1 x).congr_of_eventuallyEq hev
    have hdeq : deriv u =ᶠ[𝓝 x] fun y ↦ 2 * Real.exp (-y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hevy : u =ᶠ[𝓝 y] fun t ↦ 1 - 2 * Real.exp (-t) := by
        filter_upwards [Ioi_mem_nhds hy] with t ht
        simp [u, abs_of_pos ht]
      exact ((hd1 y).congr_of_eventuallyEq hevy).deriv
    have hd2_aux : HasDerivAt (fun y ↦ 2 * Real.exp (-y)) (-2 * Real.exp (-x)) x := by
      refine ((hasDerivAt_id x).fun_neg.exp.const_mul (2 : ℝ)).congr_deriv ?_
      dsimp only [id_eq]
      ring
    exact ⟨hd1u, hd2_aux.congr_of_eventuallyEq hdeq⟩
  have hdiff_neg : ∀ x : ℝ, x < 0 →
      HasDerivAt u (-2 * Real.exp x) x ∧
        HasDerivAt (deriv u) (-2 * Real.exp x) x := fun x hx ↦ by
    have hev : u =ᶠ[𝓝 x] fun y ↦ 1 - 2 * Real.exp y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [u, abs_of_neg hy]
    have hd1 : ∀ y : ℝ, HasDerivAt (fun t ↦ 1 - 2 * Real.exp t) (-2 * Real.exp y) y :=
      fun y ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp t) (2 * Real.exp y) y := by
          simpa using (hasDerivAt_id y).exp.const_mul (2 : ℝ)
        have h2 := (hasDerivAt_const y (1 : ℝ)).fun_sub h1
        refine h2.congr_deriv ?_
        ring
    have hd1u : HasDerivAt u (-2 * Real.exp x) x := (hd1 x).congr_of_eventuallyEq hev
    have hdeq : deriv u =ᶠ[𝓝 x] fun y ↦ -2 * Real.exp y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hevy : u =ᶠ[𝓝 y] fun t ↦ 1 - 2 * Real.exp t := by
        filter_upwards [Iio_mem_nhds hy] with t ht
        simp [u, abs_of_neg ht]
      exact ((hd1 y).congr_of_eventuallyEq hevy).deriv
    have hd2_aux : HasDerivAt (fun y ↦ -2 * Real.exp y) (-2 * Real.exp x) x := by
      simpa using (hasDerivAt_id x).exp.const_mul (-2 : ℝ)
    exact ⟨hd1u, hd2_aux.congr_of_eventuallyEq hdeq⟩
  refine le_driftResolventBCF_of_piecewise zero_lt_one (BoundedContinuousFunction.const ℝ 1) {0}
    hu_cont hu_bdd ?_ ?_
  · intro x hxF
    have hxne : x ≠ 0 := by simpa using hxF
    rcases lt_or_gt_of_ne hxne with hx | hx
    · obtain ⟨hd1, hd2⟩ := hdiff_neg x hx
      refine ⟨hd1.differentiableAt, hd2.differentiableAt, fun _ ↦ ?_⟩
      rw [driftEllipticOp_apply, hd2.deriv, hd1.deriv]
      simp [abs_of_neg hx]
    · obtain ⟨hd1, hd2⟩ := hdiff_pos x hx
      refine ⟨hd1.differentiableAt, hd2.differentiableAt, fun _ ↦ ?_⟩
      rw [driftEllipticOp_apply, hd2.deriv, hd1.deriv]
      simp [abs_of_pos hx]
  · intro z hzF _
    have hz0 : z = 0 := by simpa using hzF
    subst hz0
    refine ⟨-2, 2, ?_, ?_, Or.inl (by norm_num)⟩
    · have hL : HasDerivWithinAt (fun y : ℝ ↦ 1 - 2 * Real.exp y) (-2) (Iic 0) 0 := by
        have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.exp y) 2 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).exp.const_mul (2 : ℝ)
        have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
        simpa using h2.hasDerivWithinAt
      refine hL.congr (fun y hy ↦ by simp [abs_of_nonpos hy]) (by simp)
    · have hR : HasDerivWithinAt (fun y : ℝ ↦ 1 - 2 * Real.exp (-y)) 2 (Ici 0) 0 := by
        have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.exp (-y)) (-2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).fun_neg.exp.const_mul (2 : ℝ))
        have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
        simpa using h2.hasDerivWithinAt
      refine hR.congr (fun y hy ↦ by simp [abs_of_nonneg hy]) (by simp)

/-- Concrete piecewise-`C²` supersolution witness for `v = 0`, `α = 1`, `h ≡ 1`:
`driftResolventBCF 0 1 _ (const ℝ 1) x = 1 ≤ 1 + 2 * exp (-|x|)`. -/
theorem piecewise_supersolution_witness :
    ∀ x : ℝ, driftResolventBCF 0 1 zero_lt_one (BoundedContinuousFunction.const ℝ 1) x ≤
      1 + 2 * Real.exp (-|x|) := by
  intro x
  rw [driftResolventBCF_const, BoundedContinuousFunction.const_apply]
  linarith [Real.exp_pos (-|x|)]

/-- Sharpness counterexample for `α = 0`: the constant function `w ≡ 1` is bounded and smooth with
`driftEllipticOp v 0 (fun _ ↦ 1) x = 0 ≤ 0` everywhere, yet `w x = 1 > 0`. Thus `α > 0` is
necessary in the whole-line maximum principle. -/
theorem driftEllipticOp_zero_alpha_counterexample (v : ℝ) :
    (∀ x : ℝ, driftEllipticOp v 0 (fun _ ↦ (1 : ℝ)) x ≤ 0) ∧
      ∃ x : ℝ, (0 : ℝ) < (fun _ ↦ (1 : ℝ)) x :=
  ⟨fun x ↦ by simp, 0, zero_lt_one⟩

/-- Sharpness counterexample for reversed corner orientation: `w(x) = 2 * exp (-|x|)` is
continuous, bounded, solves `-w'' + w = 0` everywhere on `ℝ \ {0}`, and yet `w(x) > 0`
everywhere because its corner at `0` has `dL = 2 > -2 = dR`. -/
theorem piecewise_reversed_corner_counterexample :
    (∀ x : ℝ, x ≠ 0 → driftEllipticOp 0 1 (fun y ↦ 2 * Real.exp (-|y|)) x = 0) ∧
      HasDerivWithinAt (fun y : ℝ ↦ 2 * Real.exp (-|y|)) 2 (Iic 0) 0 ∧
      HasDerivWithinAt (fun y : ℝ ↦ 2 * Real.exp (-|y|)) (-2) (Ici 0) 0 ∧
      ∀ x : ℝ, 0 < 2 * Real.exp (-|x|) := by
  let w : ℝ → ℝ := fun y ↦ 2 * Real.exp (-|y|)
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun x ↦ mul_pos zero_lt_two (Real.exp_pos _)⟩
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hev : w =ᶠ[𝓝 x] fun y ↦ 2 * Real.exp y := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        simp [w, abs_of_neg hy]
      have hd1 : ∀ y : ℝ, HasDerivAt (fun t ↦ 2 * Real.exp t) (2 * Real.exp y) y := fun y ↦ by
        simpa using (hasDerivAt_id y).exp.const_mul (2 : ℝ)
      have hdeq : deriv w =ᶠ[𝓝 x] fun y ↦ 2 * Real.exp y := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        have hevy : w =ᶠ[𝓝 y] fun t ↦ 2 * Real.exp t := by
          filter_upwards [Iio_mem_nhds hy] with t ht
          simp [w, abs_of_neg ht]
        exact ((hd1 y).congr_of_eventuallyEq hevy).deriv
      have hd2 : HasDerivAt (deriv w) (2 * Real.exp x) x := (hd1 x).congr_of_eventuallyEq hdeq
      rw [driftEllipticOp_apply, hd2.deriv]
      simp [abs_of_neg hlt]
    · have hev : w =ᶠ[𝓝 x] fun y ↦ 2 * Real.exp (-y) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        simp [w, abs_of_pos hy]
      have hd1 : ∀ y : ℝ, HasDerivAt (fun t ↦ 2 * Real.exp (-t)) (-2 * Real.exp (-y)) y :=
        fun y ↦ by
          refine ((hasDerivAt_id y).fun_neg.exp.const_mul (2 : ℝ)).congr_deriv ?_
          dsimp only [id_eq]
          ring
      have hdeq : deriv w =ᶠ[𝓝 x] fun y ↦ -2 * Real.exp (-y) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        have hevy : w =ᶠ[𝓝 y] fun t ↦ 2 * Real.exp (-t) := by
          filter_upwards [Ioi_mem_nhds hy] with t ht
          simp [w, abs_of_pos ht]
        exact ((hd1 y).congr_of_eventuallyEq hevy).deriv
      have hd2_aux : HasDerivAt (fun y ↦ -2 * Real.exp (-y)) (2 * Real.exp (-x)) x := by
        refine ((hasDerivAt_id x).fun_neg.exp.const_mul (-2 : ℝ)).congr_deriv ?_
        dsimp only [id_eq]
        ring
      have hd2 : HasDerivAt (deriv w) (2 * Real.exp (-x)) x := hd2_aux.congr_of_eventuallyEq hdeq
      rw [driftEllipticOp_apply, hd2.deriv]
      simp [abs_of_pos hgt]
  · have hL : HasDerivWithinAt (fun y : ℝ ↦ 2 * Real.exp y) 2 (Iic 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).exp.const_mul (2 : ℝ)).hasDerivWithinAt
    refine hL.congr (fun y hy ↦ by simp [abs_of_nonpos hy]) (by simp)
  · have hR : HasDerivWithinAt (fun y : ℝ ↦ 2 * Real.exp (-y)) (-2) (Ici 0) 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.exp (-y)) (-2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).fun_neg.exp.const_mul (2 : ℝ))
      exact h1.hasDerivWithinAt
    refine hR.congr (fun y hy ↦ by simp [abs_of_nonneg hy]) (by simp)

end Witnesses

end ODE
