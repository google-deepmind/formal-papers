/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Classical compact-slice identities

Weighted integration by parts on a finite interval.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set MeasureTheory Filter
open scoped Interval Topology

namespace PaperLib.EuclideanSpace.KovalevLine

/-- The weighted vertical integration-by-parts identity with literal endpoints
whose cutoff values vanish. It keeps the exact error term ∫χ'²h². -/
private lemma weighted_vertical_identity
    {a b : ℝ} {h h₁ h₂ χ χ₁ : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt h (h₁ t) t)
    (hh₁ : ∀ t, HasDerivAt h₁ (h₂ t) t)
    (hχ : ∀ t, HasDerivAt χ (χ₁ t) t)
    (hχ₁C : Continuous χ₁) (hh₂C : Continuous h₂)
    (hχa : χ a = 0) (hχb : χ b = 0) :
    -(∫ t in a..b, χ t ^ 2 * h t * h₂ t) =
      (∫ t in a..b, (χ₁ t * h t + χ t * h₁ t) ^ 2) -
        ∫ t in a..b, (χ₁ t * h t) ^ 2 := by
  have hhC : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt
  have hh₁C : Continuous h₁ := continuous_iff_continuousAt.mpr fun t ↦ (hh₁ t).continuousAt
  have hχC : Continuous χ := continuous_iff_continuousAt.mpr fun t ↦ (hχ t).continuousAt
  let u : ℝ → ℝ := fun t ↦ χ t ^ 2 * h t
  let u' : ℝ → ℝ := fun t ↦ 2 * χ t * χ₁ t * h t + χ t ^ 2 * h₁ t
  have hu' (t : ℝ) : HasDerivAt u (u' t) t := by
    convert ((hχ t).pow 2).mul (hh t) using 1
    simp [u']
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun t _ ↦ hu' t) (fun t _ ↦ hh₁ t)
    ((show Continuous u' by unfold u'; fun_prop).intervalIntegrable a b)
    (hh₂C.intervalIntegrable a b)
  have hend : u b * h₁ b - u a * h₁ a = 0 := by simp [u, hχa, hχb]
  rw [hend] at hparts
  have hparts' :
      (∫ t in a..b, u' t * h₁ t) + ∫ t in a..b, u t * h₂ t = 0 := by
    rw [← intervalIntegral.integral_add]
    · exact hparts
    all_goals
      apply Continuous.intervalIntegrable
      dsimp only [u, u']
      fun_prop
  have hexpand : (∫ t in a..b, u' t * h₁ t) =
      (∫ t in a..b, (χ₁ t * h t + χ t * h₁ t) ^ 2) -
        ∫ t in a..b, (χ₁ t * h t) ^ 2 := by
    rw [← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp [u']
      ring
    all_goals
      apply Continuous.intervalIntegrable
      fun_prop
  rw [hexpand] at hparts'
  change (∫ t in a..b, (χ₁ t * h t + χ t * h₁ t) ^ 2) -
      (∫ t in a..b, (χ₁ t * h t) ^ 2) +
        (∫ t in a..b, χ t ^ 2 * h t * h₂ t) = 0 at hparts'
  linarith

/-- With h_xx + h_yy ≥ 0 and h ≥ 0, the exact vertical estimate yields the
classical lower bound for the second derivative of the weighted slice norm. -/
lemma weighted_laplacian_slice
    {a b : ℝ} {h h₁ h₂ hxx χ χ₁ : ℝ → ℝ}
    (hab : a ≤ b) (hh : ∀ t, HasDerivAt h (h₁ t) t)
    (hh₁ : ∀ t, HasDerivAt h₁ (h₂ t) t)
    (hχ : ∀ t, HasDerivAt χ (χ₁ t) t)
    (hχ₁C : Continuous χ₁) (hh₂C : Continuous h₂) (hxxC : Continuous hxx)
    (hχa : χ a = 0) (hχb : χ b = 0)
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ h t)
    (hlap : ∀ t ∈ Icc a b, 0 ≤ hxx t + h₂ t) :
    (∫ t in a..b, (χ₁ t * h t + χ t * h₁ t) ^ 2) -
        (∫ t in a..b, (χ₁ t * h t) ^ 2) ≤
      ∫ t in a..b, χ t ^ 2 * h t * hxx t := by
  have hhC : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt
  have hχC : Continuous χ := continuous_iff_continuousAt.mpr fun t ↦ (hχ t).continuousAt
  have hmono :
      (∫ t in a..b, -(χ t ^ 2 * h t * h₂ t)) ≤
        ∫ t in a..b, χ t ^ 2 * h t * hxx t := by
    apply intervalIntegral.integral_mono_on hab
      ((show Continuous (fun t ↦ -(χ t ^ 2 * h t * h₂ t)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t ↦ χ t ^ 2 * h t * hxx t) by fun_prop).intervalIntegrable _ _)
    intro t ht
    have h := mul_nonneg (mul_nonneg (sq_nonneg (χ t)) (hnonneg t ht)) (hlap t ht)
    nlinarith only [h]
  rw [intervalIntegral.integral_neg,
    weighted_vertical_identity hh hh₁ hχ hχ₁C hh₂C hχa hχb] at hmono
  exact hmono

end PaperLib.EuclideanSpace.KovalevLine
