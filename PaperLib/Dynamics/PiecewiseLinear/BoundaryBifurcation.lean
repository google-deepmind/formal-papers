module

public import PaperLib.Dynamics.PiecewiseLinear.HopfLike

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences

/-!
# Hopf-Like Boundary Bifurcations for Planar Two-Zone Piecewise-Linear Focus-Focus Systems

This module establishes asymptotic exit-curve bounds and the supercritical and subcritical
Hopf-like limit-cycle bifurcation theorems (together with linear amplitude scaling in $|z_0|$) for
planar continuous two-zone piecewise-linear Liénard systems $\dot{x} = f(x) - y$,
$\dot{y} = x - z_0$ on `EuclideanSpace ℝ (Fin 2)` in the opposite-stability focus-focus regime
$-2 < t_L < 0 < t_R < 2$.

## Main declarations

* `Dynamics.hopfLikeLeftExit_le_exp_mul_add`, `Dynamics.half_lt_hopfLikeRightExit`,
  `Dynamics.hopfLikeRightExit_le_of_near_pi`: affine upper and lower bounds on the left and right
  half-return exit curves `hopfLikeLeftExit` and `hopfLikeRightExit`.
* `Dynamics.exists_periodicTrajectory_planarTwoZoneFlow_one_of_add_neg`: supercritical Hopf-like
  limit-cycle existence at $z_0 = 1$ when $-2 < t_L < 0 < t_R < 2$ and $t_L + t_R < 0$.
* `Dynamics.periodicTrajectoryPlanarTwoZoneFlowSmul`,
  `Dynamics.periodicTrajectoryPlanarTwoZoneFlowReflect`,
  `Dynamics.exists_periodicTrajectory_planarTwoZoneFlow_of_pos_of_add_neg`,
  `Dynamics.exists_periodicTrajectory_planarTwoZoneFlow_of_neg_of_add_pos`: positive-homogeneity
  scaling and reflection-time-reversal transport of periodic trajectories (yielding linear radius
  scaling with $|z_0|$ and constant period), and supercritical ($z_0 > 0$, $t_L + t_R < 0$) and
  subcritical ($z_0 < 0$, $t_L + t_R > 0$) Hopf-like limit-cycle bifurcation theorems.

## References

* Jordi Penalva, Mathieu Desroches, Antonio E. Teruel, Catalina Vich, *Slow passage through a
  Hopf-like bifurcation in piecewise linear systems: application to elliptic bursting*,
  arXiv:2111.12416 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped Topology

namespace Dynamics

/-! ### Private coordinate and trigonometric helpers -/

private theorem euclideanTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private theorem four_sub_sq_pos {s : ℝ} (hs : |s| < 2) : 0 < 4 - s ^ 2 := by
  have hsq : s ^ 2 < 2 ^ 2 := sq_lt_sq.2 (by simpa using hs); linarith

private theorem mul_focusFreq_pos_lt_pi {s t : ℝ} (hs : |s| < 2)
    (ht : t ∈ Set.Ioo 0 (Real.pi / focusFreq s)) :
    0 < focusFreq s * t ∧ focusFreq s * t < Real.pi := by
  have hξ := focusFreq_pos hs
  exact ⟨mul_pos hξ ht.1,
    (mul_lt_mul_of_pos_left ht.2 hξ).trans_eq (mul_div_cancel₀ Real.pi hξ.ne')⟩

private theorem mul_focusFreq_pi_lt_two_pi {s τ : ℝ} (hs : |s| < 2)
    (hτ : τ ∈ Set.Ioo (Real.pi / focusFreq s) (2 * Real.pi / focusFreq s)) :
    Real.pi < focusFreq s * τ ∧ focusFreq s * τ < 2 * Real.pi := by
  have hξ := focusFreq_pos hs
  exact ⟨(mul_div_cancel₀ Real.pi hξ.ne').symm.trans_lt (mul_lt_mul_of_pos_left hτ.1 hξ),
    (mul_lt_mul_of_pos_left hτ.2 hξ).trans_eq (mul_div_cancel₀ (2 * Real.pi) hξ.ne')⟩

private theorem sin_neg_of_pi_lt_of_lt_two_pi {x : ℝ}
    (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) : Real.sin x < 0 := by
  have hpos : 0 < Real.sin (x - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h1) (by linarith)
  rw [Real.sin_sub_pi] at hpos
  linarith

private theorem mul_one_sub_half_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - x / 2) ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rcases le_or_gt x 3 with hx_le | hx_gt
    · have h1 := (Real.sin_gt_sub_cube hx_pos).le
      have : x ^ 3 / 6 ≤ x ^ 2 / 2 := by
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        nlinarith
      linarith
    · have hsin_ge : -1 ≤ Real.sin x := Real.neg_one_le_sin x
      have hquad : x * (1 - x / 2) ≤ -1 := by nlinarith
      linarith

/-! ### 1. Asymptotic exit-curve bounds -/

/-- Affine upper bound on the left half-return exit depth `Dynamics.hopfLikeLeftExit tL s` for
`-2 < tL < 0` and `s ∈ Ioo 0 (π / focusFreq tL)`. -/
theorem hopfLikeLeftExit_le_exp_mul_add {tL s : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0)
    (hs : s ∈ Set.Ioo 0 (Real.pi / focusFreq tL)) :
    hopfLikeLeftExit tL s ≤ Real.exp (tL * s / 2) * hopfLikeLeftEntry tL s + (-tL) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hξ := focusFreq_pos htL_abs
  obtain ⟨h0, hpi⟩ := mul_focusFreq_pos_lt_pi htL_abs hs
  have hsin_pos : 0 < Real.sin (focusFreq tL * s) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hexp_id : Real.exp (tL * s / 2) * Real.exp (-tL * s / 2) = 1 := by
    rw [← Real.exp_add, show tL * s / 2 + -tL * s / 2 = 0 by ring, Real.exp_zero]
  have hexp_lt : Real.exp (tL * s / 2) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith [hs.1])
  have hid : hopfLikeLeftExit tL s - Real.exp (tL * s / 2) * hopfLikeLeftEntry tL s =
      (-tL / 2) * (1 + Real.exp (tL * s / 2)) +
        focusFreq tL * (Real.exp (tL * s / 2) - 1) * (1 + Real.cos (focusFreq tL * s)) /
          Real.sin (focusFreq tL * s) := by
    apply mul_left_cancel₀ hsin_pos.ne'
    have h1 : Real.sin (focusFreq tL * s) *
        (focusFreq tL * (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) /
          Real.sin (focusFreq tL * s)) =
        focusFreq tL * (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) :=
      mul_div_cancel₀ _ hsin_pos.ne'
    have h2 : Real.sin (focusFreq tL * s) *
        (focusFreq tL * (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) /
          Real.sin (focusFreq tL * s)) =
        focusFreq tL * (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) :=
      mul_div_cancel₀ _ hsin_pos.ne'
    have h3 : Real.sin (focusFreq tL * s) *
        (focusFreq tL * (Real.exp (tL * s / 2) - 1) * (1 + Real.cos (focusFreq tL * s)) /
          Real.sin (focusFreq tL * s)) =
        focusFreq tL * (Real.exp (tL * s / 2) - 1) * (1 + Real.cos (focusFreq tL * s)) :=
      mul_div_cancel₀ _ hsin_pos.ne'
    rw [hopfLikeLeftExit_def, hopfLikeLeftEntry_def]
    calc Real.sin (focusFreq tL * s) *
            ((-tL / 2 + focusFreq tL * (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) /
                Real.sin (focusFreq tL * s)) -
              Real.exp (tL * s / 2) *
                (tL / 2 + focusFreq tL * (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) /
                  Real.sin (focusFreq tL * s)))
        = Real.sin (focusFreq tL * s) * (-tL / 2) * (1 + Real.exp (tL * s / 2)) +
            Real.sin (focusFreq tL * s) *
              (focusFreq tL * (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) /
                Real.sin (focusFreq tL * s)) -
            Real.exp (tL * s / 2) *
              (Real.sin (focusFreq tL * s) *
                (focusFreq tL * (Real.exp (-tL * s / 2) - Real.cos (focusFreq tL * s)) /
                  Real.sin (focusFreq tL * s))) := by ring
      _ = Real.sin (focusFreq tL * s) * (-tL / 2) * (1 + Real.exp (tL * s / 2)) +
            focusFreq tL * (Real.exp (tL * s / 2) - Real.cos (focusFreq tL * s)) -
            focusFreq tL * ((Real.exp (tL * s / 2) * Real.exp (-tL * s / 2)) -
              Real.exp (tL * s / 2) * Real.cos (focusFreq tL * s)) := by rw [h1, h2]; ring
      _ = Real.sin (focusFreq tL * s) * (-tL / 2) * (1 + Real.exp (tL * s / 2)) +
            focusFreq tL * (Real.exp (tL * s / 2) - 1) * (1 + Real.cos (focusFreq tL * s)) := by
            rw [hexp_id]; ring
      _ = Real.sin (focusFreq tL * s) * (-tL / 2) * (1 + Real.exp (tL * s / 2)) +
            Real.sin (focusFreq tL * s) *
              (focusFreq tL * (Real.exp (tL * s / 2) - 1) * (1 + Real.cos (focusFreq tL * s)) /
                Real.sin (focusFreq tL * s)) := by rw [h3]
      _ = Real.sin (focusFreq tL * s) *
            ((-tL / 2) * (1 + Real.exp (tL * s / 2)) +
              focusFreq tL * (Real.exp (tL * s / 2) - 1) * (1 + Real.cos (focusFreq tL * s)) /
                Real.sin (focusFreq tL * s)) := by ring
  have hterm2_nonpos : focusFreq tL * (Real.exp (tL * s / 2) - 1) *
      (1 + Real.cos (focusFreq tL * s)) / Real.sin (focusFreq tL * s) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ hsin_pos.le
    have h1 : Real.exp (tL * s / 2) - 1 ≤ 0 := by linarith
    have h2 : 0 ≤ 1 + Real.cos (focusFreq tL * s) := by
      linarith [Real.neg_one_le_cos (focusFreq tL * s)]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hξ.le h1) h2
  have hterm1_le : (-tL / 2) * (1 + Real.exp (tL * s / 2)) ≤ -tL := by nlinarith
  linarith

/-- Uniform lower bound `tR / 2 < hopfLikeRightExit tR τ` for `0 < tR < 2` and
`τ ∈ Ioo (π / focusFreq tR) (2 * π / focusFreq tR)`. -/
theorem half_lt_hopfLikeRightExit {tR τ : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hτ : τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR)) :
    tR / 2 < hopfLikeRightExit tR τ := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  obtain ⟨hθ_gt, hθ_lt⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ
  have hsin_neg : Real.sin (focusFreq tR * τ) < 0 :=
    sin_neg_of_pi_lt_of_lt_two_pi hθ_gt hθ_lt
  have hτ_pos : 0 < τ := (div_pos Real.pi_pos hξ).trans hτ.1
  have hexp_gt : 1 < Real.exp (tR * τ / 2) := Real.one_lt_exp_iff.2 (by positivity)
  have hnum_neg : Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2) < 0 := by
    linarith [Real.cos_le_one (focusFreq tR * τ)]
  have hdiv_pos : 0 <
      (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) / Real.sin (focusFreq tR * τ) :=
    div_pos_of_neg_of_neg hnum_neg hsin_neg
  rw [hopfLikeRightExit_def, mul_div_assoc]
  linarith [mul_pos hξ hdiv_pos]

/-- Affine upper bound on the right half-return exit height `Dynamics.hopfLikeRightExit tR τ` for
`0 < tR < 2` and `τ ∈ Ioo (π / focusFreq tR) ((π + 1) / focusFreq tR)`. -/
theorem hopfLikeRightExit_le_of_near_pi {tR τ rR : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hτ_gt : Real.pi / focusFreq tR < τ) (hτ_lt : τ < (Real.pi + 1) / focusFreq tR)
    (hentry : 0 < hopfLikeRightEntry tR τ) (hexp_le : Real.exp (tR * τ / 2) ≤ rR) :
    hopfLikeRightExit tR τ ≤
      rR * hopfLikeRightEntry tR τ + ((tR / 2) * (1 + rR) + focusFreq tR * (rR - 1)) := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  have hpi_τ : Real.pi < focusFreq tR * τ :=
    (mul_div_cancel₀ Real.pi hξ.ne').symm.trans_lt (mul_lt_mul_of_pos_left hτ_gt hξ)
  have hpi1_τ : focusFreq tR * τ < Real.pi + 1 :=
    (mul_lt_mul_of_pos_left hτ_lt hξ).trans_eq (mul_div_cancel₀ (Real.pi + 1) hξ.ne')
  have h2pi_τ : focusFreq tR * τ < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsin_neg : Real.sin (focusFreq tR * τ) < 0 := sin_neg_of_pi_lt_of_lt_two_pi hpi_τ h2pi_τ
  have hexp_id : Real.exp (tR * τ / 2) * Real.exp (-tR * τ / 2) = 1 := by
    rw [← Real.exp_add, show tR * τ / 2 + -tR * τ / 2 = 0 by ring, Real.exp_zero]
  have hid : hopfLikeRightExit tR τ - Real.exp (tR * τ / 2) * hopfLikeRightEntry tR τ =
      (tR / 2) * (1 + Real.exp (tR * τ / 2)) +
        focusFreq tR * (1 - Real.exp (tR * τ / 2)) * (1 + Real.cos (focusFreq tR * τ)) /
          Real.sin (focusFreq tR * τ) := by
    apply mul_left_cancel₀ hsin_neg.ne
    have h1 : Real.sin (focusFreq tR * τ) *
        (focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) /
          Real.sin (focusFreq tR * τ)) =
        focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) :=
      mul_div_cancel₀ _ hsin_neg.ne
    have h2 : Real.sin (focusFreq tR * τ) *
        (focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) /
          Real.sin (focusFreq tR * τ)) =
        focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) :=
      mul_div_cancel₀ _ hsin_neg.ne
    have h3 : Real.sin (focusFreq tR * τ) *
        (focusFreq tR * (1 - Real.exp (tR * τ / 2)) * (1 + Real.cos (focusFreq tR * τ)) /
          Real.sin (focusFreq tR * τ)) =
        focusFreq tR * (1 - Real.exp (tR * τ / 2)) * (1 + Real.cos (focusFreq tR * τ)) :=
      mul_div_cancel₀ _ hsin_neg.ne
    rw [hopfLikeRightExit_def, hopfLikeRightEntry_def]
    calc Real.sin (focusFreq tR * τ) *
            ((tR / 2 + focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) /
                Real.sin (focusFreq tR * τ)) -
              Real.exp (tR * τ / 2) *
                (-tR / 2 + focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) /
                  Real.sin (focusFreq tR * τ)))
        = Real.sin (focusFreq tR * τ) * (tR / 2) * (1 + Real.exp (tR * τ / 2)) +
            Real.sin (focusFreq tR * τ) *
              (focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) /
                Real.sin (focusFreq tR * τ)) -
            Real.exp (tR * τ / 2) *
              (Real.sin (focusFreq tR * τ) *
                (focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (-tR * τ / 2)) /
                  Real.sin (focusFreq tR * τ))) := by ring
      _ = Real.sin (focusFreq tR * τ) * (tR / 2) * (1 + Real.exp (tR * τ / 2)) +
            focusFreq tR * (Real.cos (focusFreq tR * τ) - Real.exp (tR * τ / 2)) -
            focusFreq tR * (Real.exp (tR * τ / 2) * Real.cos (focusFreq tR * τ) -
              (Real.exp (tR * τ / 2) * Real.exp (-tR * τ / 2))) := by rw [h1, h2]; ring
      _ = Real.sin (focusFreq tR * τ) * (tR / 2) * (1 + Real.exp (tR * τ / 2)) +
            focusFreq tR * (1 - Real.exp (tR * τ / 2)) * (1 + Real.cos (focusFreq tR * τ)) := by
            rw [hexp_id]; ring
      _ = Real.sin (focusFreq tR * τ) * (tR / 2) * (1 + Real.exp (tR * τ / 2)) +
            Real.sin (focusFreq tR * τ) *
              (focusFreq tR * (1 - Real.exp (tR * τ / 2)) * (1 + Real.cos (focusFreq tR * τ)) /
                Real.sin (focusFreq tR * τ)) := by rw [h3]
      _ = Real.sin (focusFreq tR * τ) *
            ((tR / 2) * (1 + Real.exp (tR * τ / 2)) +
              focusFreq tR * (1 - Real.exp (tR * τ / 2)) * (1 + Real.cos (focusFreq tR * τ)) /
                Real.sin (focusFreq tR * τ)) := by ring
  set δ := focusFreq tR * τ - Real.pi
  have hδ_pos : 0 < δ := sub_pos.2 hpi_τ
  have hδ_lt : δ < 1 := by dsimp [δ]; linarith
  have hcos_le : 1 + Real.cos (focusFreq tR * τ) ≤ δ ^ 2 / 2 := by
    have h1 : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
    have h2 : Real.cos (focusFreq tR * τ) = -Real.cos δ := by
      have : focusFreq tR * τ = δ + Real.pi := by dsimp [δ]; ring
      rw [this, Real.cos_add_pi]
    linarith
  have hsin_bound : δ / 2 ≤ -Real.sin (focusFreq tR * τ) := by
    have h1 := mul_one_sub_half_le_sin hδ_pos.le
    have h2 : Real.sin (focusFreq tR * τ) = -Real.sin δ := by
      have : focusFreq tR * τ = δ + Real.pi := by dsimp [δ]; ring
      rw [this, Real.sin_add_pi]
    nlinarith
  have hτ_pos : 0 < τ := (div_pos Real.pi_pos hξ).trans hτ_gt
  have hexp_gt : 1 < Real.exp (tR * τ / 2) := Real.one_lt_exp_iff.2 (by positivity)
  have hterm2_le : focusFreq tR * (1 - Real.exp (tR * τ / 2)) *
      (1 + Real.cos (focusFreq tR * τ)) / Real.sin (focusFreq tR * τ) ≤
      focusFreq tR * (rR - 1) := by
    have hrewrite : focusFreq tR * (1 - Real.exp (tR * τ / 2)) *
        (1 + Real.cos (focusFreq tR * τ)) / Real.sin (focusFreq tR * τ) =
        (focusFreq tR * (Real.exp (tR * τ / 2) - 1) * (1 + Real.cos (focusFreq tR * τ))) /
          (-Real.sin (focusFreq tR * τ)) := by ring
    rw [hrewrite, div_le_iff₀ (by linarith)]
    have hnum_le : focusFreq tR * (Real.exp (tR * τ / 2) - 1) *
        (1 + Real.cos (focusFreq tR * τ)) ≤ focusFreq tR * (rR - 1) * (δ / 2) := by
      have ha : 0 ≤ focusFreq tR * (Real.exp (tR * τ / 2) - 1) := by nlinarith
      have hb : focusFreq tR * (Real.exp (tR * τ / 2) - 1) ≤ focusFreq tR * (rR - 1) := by
        nlinarith
      calc focusFreq tR * (Real.exp (tR * τ / 2) - 1) * (1 + Real.cos (focusFreq tR * τ))
          ≤ focusFreq tR * (Real.exp (tR * τ / 2) - 1) * (δ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hcos_le ha
        _ ≤ focusFreq tR * (rR - 1) * (δ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ focusFreq tR * (rR - 1) * (δ / 2) := by
            have : δ ^ 2 / 2 ≤ δ / 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left this (by nlinarith)
    exact hnum_le.trans (mul_le_mul_of_nonneg_left hsin_bound (by nlinarith))
  nlinarith

/-! ### 2. Supercritical Hopf-like limit-cycle bifurcation and linear radius scaling -/

/-- **Supercritical Hopf-like bifurcation at `z₀ = 1`.** In the opposite-stability focus-focus
regime `-2 < tL < 0 < tR < 2` with `tL + tR < 0`, `Dynamics.planarTwoZoneFlow tL tR 1` possesses a
periodic trajectory `p` crossing `{0} × (0, ∞)` with `p.point.ofLp 0 = 0` and
`0 < p.point.ofLp 1`. -/
theorem exists_periodicTrajectory_planarTwoZoneFlow_one_of_add_neg {tL tR : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) (hsum : tL + tR < 0) :
    ∃ p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR 1),
      p.point.ofLp 0 = 0 ∧ 0 < p.point.ofLp 1 := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξL := focusFreq_pos htL_abs
  have hξR := focusFreq_pos htR_abs
  set TL := Real.pi / focusFreq tL
  set TR := Real.pi / focusFreq tR
  set T2 := 2 * Real.pi / focusFreq tR
  have hTL_pos : 0 < TL := div_pos Real.pi_pos hξL
  have hTR_pos : 0 < TR := div_pos Real.pi_pos hξR
  have hTR_lt_T2 : TR < T2 := by
    dsimp [TR, T2]
    exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hξR
  have hw_neg : weightedTrace tL + weightedTrace tR < 0 :=
    (add_neg_iff_weightedTrace_add_neg (abs_lt.1 htL_abs) (abs_lt.1 htR_abs)).1 hsum
  set ε := -(weightedTrace tL + weightedTrace tR) * Real.pi / 3
  have hε_pos : 0 < ε := by dsimp [ε]; nlinarith [Real.pi_pos]
  set rL := Real.exp (weightedTrace tL * Real.pi + ε)
  set rR := Real.exp (weightedTrace tR * Real.pi + ε)
  have hrR_gt_one : 1 < rR := by
    refine Real.one_lt_exp_iff.2 ?_
    have hwR : 0 < weightedTrace tR := by
      rw [weightedTrace_def]
      exact div_pos htR₁ (Real.sqrt_pos.2 (four_sub_sq_pos htR_abs))
    nlinarith [Real.pi_pos]
  have hr_prod_lt_one : rR * rL < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    dsimp [ε]
    nlinarith [Real.pi_pos]
  set CR := (tR / 2) * (1 + rR) + focusFreq tR * (rR - 1)
  set C := rR * (-tL) + CR
  have hτ_lim_ex : ∃ τ_lim ∈ Set.Ioo TR (min ((Real.pi + 1) / focusFreq tR) T2),
      tR * τ_lim / 2 ≤ weightedTrace tR * Real.pi + ε ∧
      0 < hopfLikeRightEntry tR τ_lim := by
    have hupper_gt : TR < min ((Real.pi + 1) / focusFreq tR) T2 := by
      refine lt_min ?_ hTR_lt_T2
      dsimp [TR]
      exact div_lt_div_of_pos_right (by linarith) hξR
    have hev1 : ∀ᶠ τ in 𝓝[>] TR, tR * τ / 2 < weightedTrace tR * Real.pi + ε := by
      have hcont_at : ContinuousAt (fun τ ↦ tR * τ / 2) TR := by fun_prop
      have hval : tR * TR / 2 < weightedTrace tR * Real.pi + ε := by
        dsimp [TR]; rw [mul_pi_div_focusFreq_div_two]; linarith
      exact (tendsto_order.1 (hcont_at.tendsto.mono_left nhdsWithin_le_nhds)).2 _ hval
    have hev2 : ∀ᶠ τ in 𝓝[>] TR, 0 < hopfLikeRightEntry tR τ :=
      (tendsto_atTop.1 (tendsto_hopfLikeRightEntry_nhdsGT_pi htR₁ htR₂)) 1
        |>.mono fun _ h ↦ by linarith
    obtain ⟨τ_lim, ⟨h1, hpos⟩, h2⟩ := ((hev1.and hev2).and (Ioo_mem_nhdsGT hupper_gt)).exists
    exact ⟨τ_lim, h2, h1.le, hpos⟩
  obtain ⟨τ_lim, hτ_lim_mem, hτ_lim_exp, hτ_lim_pos⟩ := hτ_lim_ex
  have hτ_lim_Ioo : τ_lim ∈ Set.Ioo TR T2 :=
    ⟨hτ_lim_mem.1, hτ_lim_mem.2.trans_le (min_le_right _ _)⟩
  have hs_low_ex : ∃ s_low ∈ Set.Ioo 0 TL, hopfLikeLeftEntry tL s_low < tR / 2 := by
    have hev := (tendsto_order.1 (tendsto_hopfLikeLeftEntry_nhdsGT_zero htL₁ htL₂)).2
      (tR / 2) (half_pos htR₁)
    obtain ⟨s_low, h1, h2⟩ := (hev.and (Ioo_mem_nhdsGT hTL_pos)).exists
    exact ⟨s_low, h2, h1⟩
  obtain ⟨s_low, hs_low_mem, hs_low_lt⟩ := hs_low_ex
  have hs_high_ex : ∃ s_high ∈ Set.Ioo s_low TL,
      tL * s_high / 2 ≤ weightedTrace tL * Real.pi + ε ∧
      hopfLikeRightEntry tR τ_lim < hopfLikeLeftExit tL s_high ∧
      C < (1 - rR * rL) * hopfLikeLeftEntry tL s_high := by
    have hev1 : ∀ᶠ s in 𝓝[<] TL, tL * s / 2 < weightedTrace tL * Real.pi + ε := by
      have hcont_at : ContinuousAt (fun s ↦ tL * s / 2) TL := by fun_prop
      have hval : tL * TL / 2 < weightedTrace tL * Real.pi + ε := by
        dsimp [TL]; rw [mul_pi_div_focusFreq_div_two]; linarith
      exact (tendsto_order.1 (hcont_at.tendsto.mono_left nhdsWithin_le_nhds)).2 _ hval
    have hev2 : ∀ᶠ s in 𝓝[<] TL, hopfLikeRightEntry tR τ_lim < hopfLikeLeftExit tL s :=
      (tendsto_atTop.1 (tendsto_hopfLikeLeftExit_nhdsLT_pi htL₁ htL₂))
        (hopfLikeRightEntry tR τ_lim + 1) |>.mono fun _ h ↦ by linarith
    have hev3 : ∀ᶠ s in 𝓝[<] TL, C < (1 - rR * rL) * hopfLikeLeftEntry tL s := by
      have h1r : 0 < 1 - rR * rL := by linarith
      have hlim := (tendsto_hopfLikeLeftEntry_nhdsLT_pi htL₁ htL₂).const_mul_atTop h1r
      exact (tendsto_atTop.1 hlim) (C + 1) |>.mono fun _ h ↦ by linarith
    obtain ⟨s_high, ⟨⟨h1, h2⟩, h3⟩, hmem⟩ :=
      (((hev1.and hev2).and hev3).and (Ioo_mem_nhdsLT hs_low_mem.2)).exists
    exact ⟨s_high, hmem, h1.le, h2, h3⟩
  obtain ⟨s_high, hs_high_mem, hs_high_exp, hs_high_exit, hs_high_entry⟩ := hs_high_ex
  have hsub_TL : Set.Icc s_low s_high ⊆ Set.Ioo 0 TL :=
    fun s hs ↦ ⟨hs_low_mem.1.trans_le hs.1, hs.2.trans_lt hs_high_mem.2⟩
  have hcont_y0 : ContinuousOn (hopfLikeLeftEntry tL) (Set.Icc s_low s_high) :=
    (continuousOn_hopfLikeLeftEntry htL_abs).mono hsub_TL
  have hcont_y1 : ContinuousOn (hopfLikeLeftExit tL) (Set.Icc s_low s_high) :=
    (continuousOn_hopfLikeLeftExit htL_abs).mono hsub_TL
  have hne_Icc : (Set.Icc s_low s_high).Nonempty := ⟨s_low, ⟨le_rfl, hs_high_mem.1.le⟩⟩
  obtain ⟨s_min, hs_min_mem, hs_min_le⟩ := isCompact_Icc.exists_isMinOn hne_Icc hcont_y1
  obtain ⟨s_max, hs_max_mem, hs_max_ge⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcont_y1
  set m := hopfLikeLeftExit tL s_min
  set M := hopfLikeLeftExit tL s_max
  have hm_pos : 0 < m := hopfLikeLeftExit_pos htL₁ htL₂ (hsub_TL hs_min_mem)
  set y_lo := min (m / 2) (hopfLikeRightEntry tR τ_lim / 2)
  have hy_lo_pos : 0 < y_lo := lt_min (half_pos hm_pos) (half_pos hτ_lim_pos)
  have hτa_ex : ∃ τa ∈ Set.Ioo TR τ_lim, M < hopfLikeRightEntry tR τa := by
    have hev : ∀ᶠ τ in 𝓝[>] TR, M < hopfLikeRightEntry tR τ :=
      (tendsto_atTop.1 (tendsto_hopfLikeRightEntry_nhdsGT_pi htR₁ htR₂)) (M + 1)
        |>.mono fun _ h ↦ by dsimp [M] at h ⊢; linarith
    obtain ⟨τa, h1, h2⟩ := (hev.and (Ioo_mem_nhdsGT hτ_lim_mem.1)).exists
    exact ⟨τa, h2, h1⟩
  obtain ⟨τa, hτa_mem, hτa_gt⟩ := hτa_ex
  obtain ⟨τb, hτb_Ioo, hτb_eq⟩ := exists_hopfLikeRightEntry_eq (y₁ := y_lo) htR₁ htR₂
  have hτa_Ioo : τa ∈ Set.Ioo TR T2 := ⟨hτa_mem.1, hτa_mem.2.trans hτ_lim_Ioo.2⟩
  have hτ_lim_lt_τb : τ_lim < τb := by
    by_contra! hle
    obtain ⟨_, hanti⟩ := strictAntiOn_hopfLikeRightEntry_Icc htR₁ htR₂ hτb_Ioo hτ_lim_Ioo hτ_lim_pos
    have h1 := hanti.antitoneOn ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    have h2 : y_lo ≤ hopfLikeRightEntry tR τ_lim / 2 := min_le_right _ _
    dsimp [y_lo] at hτb_eq h2
    linarith
  have hτa_lt_τb : τa < τb := hτa_mem.2.trans hτ_lim_lt_τb
  obtain ⟨hτ_pos_Icc, hτ_anti⟩ :=
    strictAntiOn_hopfLikeRightEntry_Icc htR₁ htR₂ hτa_Ioo hτb_Ioo (hτb_eq ▸ hy_lo_pos)
  have hcont_rE : ContinuousOn (hopfLikeRightEntry tR) (Set.Icc τa τb) :=
    (continuousOn_hopfLikeRightEntry htR_abs).mono
      fun τ hτ ↦ ⟨hτa_Ioo.1.trans_le hτ.1, hτ.2.trans_lt hτb_Ioo.2⟩
  have hcont_rX : ContinuousOn (hopfLikeRightExit tR) (Set.Icc τa τb) :=
    (continuousOn_hopfLikeRightExit htR_abs).mono
      fun τ hτ ↦ ⟨hτa_Ioo.1.trans_le hτ.1, hτ.2.trans_lt hτb_Ioo.2⟩
  have hex_uniq : ∀ s ∈ Set.Icc s_low s_high,
      ∃ τ ∈ Set.Icc τa τb, hopfLikeRightEntry tR τ = hopfLikeLeftExit tL s := by
    intro s hs
    have hy_lo_le : hopfLikeRightEntry tR τb ≤ hopfLikeLeftExit tL s := by
      have hm_le : m ≤ hopfLikeLeftExit tL s := hs_min_le hs
      have hyl : y_lo ≤ m / 2 := min_le_left _ _
      dsimp [m, y_lo] at hm_le hyl hτb_eq hm_pos
      linarith
    have hy_hi : hopfLikeLeftExit tL s ≤ hopfLikeRightEntry tR τa := by
      have hle_M : hopfLikeLeftExit tL s ≤ M := hs_max_ge hs
      dsimp [M] at hle_M hτa_gt
      linarith
    exact intermediate_value_Icc' hτa_lt_τb.le hcont_rE ⟨hy_lo_le, hy_hi⟩
  classical
  let τFun : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Icc s_low s_high then Classical.choose (hex_uniq s hs) else τa
  have hτFun_mem : ∀ s ∈ Set.Icc s_low s_high, τFun s ∈ Set.Icc τa τb := fun s hs ↦ by
    dsimp only [τFun]
    split_ifs
    exact (Classical.choose_spec (hex_uniq s hs)).1
  have hτFun_eq : ∀ s ∈ Set.Icc s_low s_high,
      hopfLikeRightEntry tR (τFun s) = hopfLikeLeftExit tL s := fun s hs ↦ by
    dsimp only [τFun]
    split_ifs
    exact (Classical.choose_spec (hex_uniq s hs)).2
  have hτFun_cont : ContinuousOn τFun (Set.Icc s_low s_high) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine SeqContinuous.continuous fun u x hux ↦ ?_
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨τ0, hτ0, φ, hφ_mono, hsub⟩ :=
      isCompact_Icc.tendsto_subseq fun n ↦ hτFun_mem (u (ns n)) (u (ns n)).property
    refine ⟨φ, ?_⟩
    have h_lhs : Tendsto (fun n ↦ hopfLikeRightEntry tR (τFun (u (ns (φ n))))) atTop
        (𝓝 (hopfLikeRightEntry tR τ0)) :=
      (hcont_rE.continuousWithinAt hτ0).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hsub,
          Filter.Eventually.of_forall fun n ↦ hτFun_mem (u (ns (φ n))) (u (ns (φ n))).property⟩)
    have h_u_sub : Tendsto (fun n ↦ (u (ns (φ n)) : ℝ)) atTop (𝓝 (x : ℝ)) :=
      (continuous_subtypeVal.tendsto x).comp (hux.comp (hns.comp hφ_mono.tendsto_atTop))
    have h_rhs : Tendsto (fun n ↦ hopfLikeLeftExit tL (u (ns (φ n)))) atTop
        (𝓝 (hopfLikeLeftExit tL x)) :=
      (hcont_y1.continuousWithinAt x.property).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h_u_sub,
          Filter.Eventually.of_forall fun n ↦ (u (ns (φ n))).property⟩)
    have h_congr : (fun n ↦ hopfLikeRightEntry tR (τFun (u (ns (φ n))))) =
        (fun n ↦ hopfLikeLeftExit tL (u (ns (φ n)))) :=
      funext fun n ↦ hτFun_eq (u (ns (φ n))) (u (ns (φ n))).property
    rw [h_congr] at h_lhs
    have heq_val : hopfLikeRightEntry tR τ0 = hopfLikeRightEntry tR (τFun x) :=
      (tendsto_nhds_unique h_lhs h_rhs).trans (hτFun_eq x x.property).symm
    have hτ_eq : τ0 = τFun x := hτ_anti.injOn hτ0 (hτFun_mem x x.property) heq_val
    simpa [Set.domRestrict, Function.comp_def, hτ_eq] using hsub
  let D : ℝ → ℝ := fun s ↦ hopfLikeRightExit tR (τFun s) - hopfLikeLeftEntry tL s
  have hD_cont : ContinuousOn D (Set.Icc s_low s_high) :=
    (hcont_rX.comp hτFun_cont hτFun_mem).sub hcont_y0
  have hD_low : 0 < D s_low := by
    have hτ_low_Ioo : τFun s_low ∈ Set.Ioo TR T2 := by
      have hm := hτFun_mem s_low ⟨le_rfl, hs_high_mem.1.le⟩
      exact ⟨hτa_Ioo.1.trans_le hm.1, hm.2.trans_lt hτb_Ioo.2⟩
    have hr_gt := half_lt_hopfLikeRightExit htR₁ htR₂ hτ_low_Ioo
    dsimp [D]; linarith
  have hD_high : D s_high < 0 := by
    have hs_hi_cc : s_high ∈ Set.Icc s_low s_high := ⟨hs_high_mem.1.le, le_rfl⟩
    have hτ_hi_cc := hτFun_mem s_high hs_hi_cc
    have hτ_lim_cc : τ_lim ∈ Set.Icc τa τb := ⟨hτa_mem.2.le, hτ_lim_lt_τb.le⟩
    have hτ_hi_lt_lim : τFun s_high < τ_lim := by
      by_contra! hge
      have h1 := hτ_anti.antitoneOn hτ_lim_cc hτ_hi_cc hge
      rw [hτFun_eq s_high hs_hi_cc] at h1
      linarith
    have hτ_hi_gt_TR : TR < τFun s_high := hτa_Ioo.1.trans_le hτ_hi_cc.1
    have hτ_hi_lt_pi1 : τFun s_high < (Real.pi + 1) / focusFreq tR :=
      hτ_hi_lt_lim.trans (hτ_lim_mem.2.trans_le (min_le_left _ _))
    have hexpR : Real.exp (tR * τFun s_high / 2) ≤ rR := by
      refine Real.exp_le_exp.2 ?_
      have : tR * τFun s_high / 2 ≤ tR * τ_lim / 2 := by nlinarith
      exact this.trans hτ_lim_exp
    have hexpL : Real.exp (tL * s_high / 2) ≤ rL := Real.exp_le_exp.2 hs_high_exp
    have hR_bound := hopfLikeRightExit_le_of_near_pi htR₁ htR₂ hτ_hi_gt_TR hτ_hi_lt_pi1
      (hτ_pos_Icc (τFun s_high) hτ_hi_cc) hexpR
    have hL_bound := hopfLikeLeftExit_le_exp_mul_add htL₁ htL₂ ⟨hs_low_mem.1.trans hs_high_mem.1,
      hs_high_mem.2⟩
    rw [hτFun_eq s_high hs_hi_cc] at hR_bound
    have hy0_pos := hopfLikeLeftEntry_pos htL₁ htL₂ ⟨hs_low_mem.1.trans hs_high_mem.1,
      hs_high_mem.2⟩
    have hstep1 : hopfLikeLeftExit tL s_high ≤ rL * hopfLikeLeftEntry tL s_high + (-tL) := by
      nlinarith
    have hstep2 : hopfLikeRightExit tR (τFun s_high) ≤
        (rR * rL) * hopfLikeLeftEntry tL s_high + C := by
      dsimp [C, CR] at hR_bound ⊢
      nlinarith [show 0 < rR by positivity]
    dsimp [D]
    dsimp [C, CR] at hs_high_entry hstep2
    linarith
  obtain ⟨s0, hs0_cc, hD0⟩ :=
    intermediate_value_Icc' hs_high_mem.1.le hD_cont ⟨hD_high.le, hD_low.le⟩
  have hs0_Ioo : s0 ∈ Set.Ioo 0 TL := hsub_TL hs0_cc
  have hτ0_cc := hτFun_mem s0 hs0_cc
  have hτ0_Ioo : τFun s0 ∈ Set.Ioo TR T2 :=
    ⟨hτa_Ioo.1.trans_le hτ0_cc.1, hτ0_cc.2.trans_lt hτb_Ioo.2⟩
  have hy0_pos : 0 < hopfLikeLeftEntry tL s0 := hopfLikeLeftEntry_pos htL₁ htL₂ hs0_Ioo
  have hmatch_mid : hopfLikeRightEntry tR (τFun s0) = hopfLikeLeftExit tL s0 :=
    hτFun_eq s0 hs0_cc
  have hmatch_end : hopfLikeRightExit tR (τFun s0) = hopfLikeLeftEntry tL s0 :=
    sub_eq_zero.1 hD0
  set w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, hopfLikeLeftEntry tL s0]
  have hperiod_pos : 0 < s0 + τFun s0 :=
    add_pos hs0_Ioo.1 ((div_pos Real.pi_pos hξR).trans hτ0_Ioo.1)
  have happly : planarTwoZoneFlow tL tR 1 (s0 + τFun s0) w0 = w0 := by
    rw [add_comm s0, Flow.map_add, planarTwoZoneFlow_one_half_return_left htL₁ htL₂ hs0_Ioo]
    have hmid_pt : WithLp.toLp 2 ![0, -hopfLikeLeftExit tL s0] =
        WithLp.toLp 2 ![0, -hopfLikeRightEntry tR (τFun s0)] :=
      euclideanTwo_ext rfl (by simp only [Matrix.cons_val_one, hmatch_mid])
    rw [hmid_pt, planarTwoZoneFlow_one_half_return_right htR₁ htR₂ hτ0_Ioo
      (hτ_pos_Icc (τFun s0) hτ0_cc)]
    exact euclideanTwo_ext rfl (by simp only [w0, Matrix.cons_val_one, hmatch_end])
  have hnot_rest : ∃ t, planarTwoZoneFlow tL tR 1 t w0 ≠ w0 := by
    rw [← not_forall, forall_planarTwoZoneFlow_eq_self_iff]
    intro heq
    have h0 : w0.ofLp 0 = (planarTwoZoneEq tL tR 1).ofLp 0 := congrArg (fun u ↦ u.ofLp 0) heq
    simp [w0, planarTwoZoneEq_ofLp_zero] at h0
  exact ⟨⟨w0, s0 + τFun s0, hperiod_pos, happly, hnot_rest⟩, rfl, hy0_pos⟩

/-- Positive-homogeneity scaling of periodic trajectories of `Dynamics.planarTwoZoneFlow`:
for any `c > 0`, scaling `p.point` by `c` yields a periodic trajectory at switching offset
`c * z₀` with identical period `p.period` and linearly scaled point `c • p.point`. -/
noncomputable def periodicTrajectoryPlanarTwoZoneFlowSmul {tL tR z₀ c : ℝ} (hc : 0 < c)
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀)) :
    Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR (c * z₀)) where
  point := c • p.point
  period := p.period
  period_pos := p.period_pos
  apply_period := by
    rw [planarTwoZoneFlow_smul hc tL tR z₀ p.period p.point, p.apply_period]
  exists_apply_ne := by
    obtain ⟨t, ht⟩ := p.exists_apply_ne
    refine ⟨t, fun heq ↦ ht ?_⟩
    rw [planarTwoZoneFlow_smul hc tL tR z₀ t p.point] at heq
    exact smul_right_injective _ hc.ne' heq

/-- Base point of `Dynamics.periodicTrajectoryPlanarTwoZoneFlowSmul`. -/
@[simp, grind =] theorem periodicTrajectoryPlanarTwoZoneFlowSmul_point {tL tR z₀ c : ℝ}
    (hc : 0 < c) (p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀)) :
    (periodicTrajectoryPlanarTwoZoneFlowSmul hc p).point = c • p.point := by rfl

/-- Period of `Dynamics.periodicTrajectoryPlanarTwoZoneFlowSmul`. -/
@[simp, grind =] theorem periodicTrajectoryPlanarTwoZoneFlowSmul_period {tL tR z₀ c : ℝ}
    (hc : 0 < c) (p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀)) :
    (periodicTrajectoryPlanarTwoZoneFlowSmul hc p).period = p.period := by rfl

/-- Reflection--time-reversal transport of periodic trajectories of `Dynamics.planarTwoZoneFlow`:
applying `Dynamics.planarReflectX` carries a periodic trajectory at `(-tR, -tL, -z₀)` to a
periodic trajectory at `(tL, tR, z₀)` of identical period. -/
noncomputable def periodicTrajectoryPlanarTwoZoneFlowReflect {tL tR z₀ : ℝ}
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow (-tR) (-tL) (-z₀))) :
    Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀) where
  point := planarReflectX p.point
  period := p.period
  period_pos := p.period_pos
  apply_period := by
    have href := planarTwoZoneFlow_neg_planarReflectX tL tR (-z₀) (-p.period) p.point
    rw [neg_neg, neg_neg] at href
    rw [href]
    congr 1
    have hinv : planarTwoZoneFlow (-tR) (-tL) (-z₀) p.period
        (planarTwoZoneFlow (-tR) (-tL) (-z₀) (-p.period) p.point) =
        planarTwoZoneFlow (-tR) (-tL) (-z₀) p.period p.point := by
      rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply, p.apply_period]
    exact ((planarTwoZoneFlow (-tR) (-tL) (-z₀)).toHomeomorph p.period).injective hinv
  exists_apply_ne := by
    obtain ⟨t, ht⟩ := p.exists_apply_ne
    refine ⟨-t, fun heq ↦ ht ?_⟩
    have href := planarTwoZoneFlow_neg_planarReflectX tL tR (-z₀) t p.point
    rw [neg_neg] at href
    rw [href] at heq
    exact planarReflectX_involutive.injective heq

/-- Base point of `Dynamics.periodicTrajectoryPlanarTwoZoneFlowReflect`. -/
@[simp, grind =] theorem periodicTrajectoryPlanarTwoZoneFlowReflect_point {tL tR z₀ : ℝ}
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow (-tR) (-tL) (-z₀))) :
    (periodicTrajectoryPlanarTwoZoneFlowReflect p).point = planarReflectX p.point := by rfl

/-- Period of `Dynamics.periodicTrajectoryPlanarTwoZoneFlowReflect`. -/
@[simp, grind =] theorem periodicTrajectoryPlanarTwoZoneFlowReflect_period {tL tR z₀ : ℝ}
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow (-tR) (-tL) (-z₀))) :
    (periodicTrajectoryPlanarTwoZoneFlowReflect p).period = p.period := by rfl

/-- **Supercritical Hopf-like bifurcation for all `z₀ > 0` with linear radius scaling.** When
`-2 < tL < 0 < tR < 2` and `tL + tR < 0`, there exists a unit-offset periodic trajectory `p₁` at
`z₀ = 1` crossing `{0} × (0, ∞)` such that for every `z₀ > 0`, scaling `p₁` by `|z₀|` yields a
periodic trajectory of `planarTwoZoneFlow tL tR z₀` of identical period `p₁.period` and linearly
scaled crossing point `|z₀| • p₁.point` on `{0} × (0, ∞)`. -/
theorem exists_periodicTrajectory_planarTwoZoneFlow_of_pos_of_add_neg {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : tL + tR < 0) (hz₀ : 0 < z₀) :
    ∃ p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀),
      p.point.ofLp 0 = 0 ∧ 0 < p.point.ofLp 1 ∧
      ∃ p₁ : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR 1),
        p₁.point.ofLp 0 = 0 ∧ 0 < p₁.point.ofLp 1 ∧
        p.point = |z₀| • p₁.point ∧ p.period = p₁.period := by
  obtain ⟨p₁, hp₁_0, hp₁_1⟩ :=
    exists_periodicTrajectory_planarTwoZoneFlow_one_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum
  refine ⟨⟨z₀ • p₁.point, p₁.period, p₁.period_pos, ?_, ?_⟩, ?_, ?_,
    p₁, hp₁_0, hp₁_1, ?_, rfl⟩
  · have hsmul := planarTwoZoneFlow_smul hz₀ tL tR 1 p₁.period p₁.point
    rw [mul_one] at hsmul
    rw [hsmul, p₁.apply_period]
  · obtain ⟨t, ht⟩ := p₁.exists_apply_ne
    refine ⟨t, fun heq ↦ ht ?_⟩
    have hsmul := planarTwoZoneFlow_smul hz₀ tL tR 1 t p₁.point
    rw [mul_one] at hsmul
    rw [hsmul] at heq
    exact smul_right_injective _ hz₀.ne' heq
  · simp [hp₁_0]
  · simp [mul_pos hz₀ hp₁_1]
  · rw [abs_of_pos hz₀]

/-! ### 3. Subcritical Hopf-like limit-cycle bifurcation for `z₀ < 0` when `0 < tL + tR` -/

/-- **Subcritical Hopf-like bifurcation for all `z₀ < 0` with linear radius scaling.** When
`-2 < tL < 0 < tR < 2` and `0 < tL + tR`, for every `z₀ < 0` there exists a periodic trajectory
`p` of `Dynamics.planarTwoZoneFlow tL tR z₀` crossing `{0} × (0, ∞)` obtained by scaling a
unit-offset reference periodic trajectory at `z₀ = -1` linearly by `|z₀|` with constant period. -/
theorem exists_periodicTrajectory_planarTwoZoneFlow_of_neg_of_add_pos {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : 0 < tL + tR) (hz₀ : z₀ < 0) :
    ∃ p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀),
      p.point.ofLp 0 = 0 ∧ 0 < p.point.ofLp 1 ∧
      ∃ p₁ : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR (-1)),
        p₁.point.ofLp 0 = 0 ∧ 0 < p₁.point.ofLp 1 ∧
        p.point = |z₀| • p₁.point ∧ p.period = p₁.period := by
  obtain ⟨q₁, hq₁_0, hq₁_1⟩ :=
    exists_periodicTrajectory_planarTwoZoneFlow_one_of_add_neg
      (tL := -tR) (tR := -tL)
      (neg_lt_neg htR₂) (neg_lt_zero.2 htR₁) (neg_pos.2 htL₂) (neg_lt.1 htL₁)
      (by linarith [hsum])
  have hq₁_per : planarTwoZoneFlow (-tR) (-tL) (- -1) q₁.period q₁.point = q₁.point := by
    rw [neg_neg]; exact q₁.apply_period
  have hq₁_ne : ∃ t, planarTwoZoneFlow (-tR) (-tL) (- -1) t q₁.point ≠ q₁.point := by
    rw [neg_neg]; exact q₁.exists_apply_ne
  let p₁ : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR (-1)) :=
    periodicTrajectoryPlanarTwoZoneFlowReflect
      ⟨q₁.point, q₁.period, q₁.period_pos, hq₁_per, hq₁_ne⟩
  have hp₁_pt : p₁.point = planarReflectX q₁.point := rfl
  have hp₁_0 : p₁.point.ofLp 0 = 0 := by
    rw [hp₁_pt, planarReflectX_ofLp_zero, hq₁_0, neg_zero]
  have hp₁_1 : 0 < p₁.point.ofLp 1 := by
    rw [hp₁_pt, planarReflectX_ofLp_one]; exact hq₁_1
  have habs_pos : 0 < |z₀| := abs_pos.2 hz₀.ne
  have hz_eq : |z₀| * (-1) = z₀ := by rw [abs_of_neg hz₀]; ring
  refine ⟨⟨|z₀| • p₁.point, p₁.period, p₁.period_pos, ?_, ?_⟩, ?_, ?_,
    p₁, hp₁_0, hp₁_1, rfl, rfl⟩
  · have hsmul := planarTwoZoneFlow_smul habs_pos tL tR (-1) p₁.period p₁.point
    rw [hz_eq] at hsmul
    rw [hsmul, p₁.apply_period]
  · obtain ⟨t, ht⟩ := p₁.exists_apply_ne
    refine ⟨t, fun heq ↦ ht ?_⟩
    have hsmul := planarTwoZoneFlow_smul habs_pos tL tR (-1) t p₁.point
    rw [hz_eq] at hsmul
    rw [hsmul] at heq
    exact smul_right_injective _ habs_pos.ne' heq
  · simp [hp₁_0]
  · simp [mul_pos habs_pos hp₁_1]

end Dynamics
